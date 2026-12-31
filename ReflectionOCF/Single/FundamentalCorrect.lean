import ReflectionOCF.Single.FundamentalSequences
import ReflectionOCF.Single.NotationCorrect

/-!
# The normal form `mk a x` of `C(a, x)`

All nodes that the fundamental sequences build are of the form `mk a x`. `CT.mk_legal`, `CT.mk_val`: if `a` is legal and `x` is a legal value, then `mk a x` is legal and denotes `C(a, x)`.
`CT.crit_max`: `crit v` is the largest critical part of `v`. `CT.crit_lt`: it is a legal term below `v`.

That `seq v n` converges to `v` is not proved; see `FUNDAMENTAL_SEQUENCES.md`.
-/
noncomputable section
open Ordinal Set
namespace ROCF
open Single Single.Ct
open Nt (Tt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
namespace CT
variable {T : Ordinal.{0}} {n : ℕ} {x y a b θ : CT}
theorem max'_or (x y : CT) : max' x y = x ∨ max' x y = y := by unfold max'; split <;> simp
theorem max'_le (hL : Large T) (hx : Lg T n (e x)) (hy : Lg T n (e y)) : Ct.val T (e x) ≤ Ct.val T (e (max' x y)) ∧ Ct.val T (e y) ≤ Ct.val T (e (max' x y)) := by
  unfold max'
  split
  · rename_i h; exact ⟨((lt_lg hL hx hy).1 h).le, le_rfl⟩
  · rename_i h; exact ⟨le_rfl, not_lt.1 fun h' => h ((lt_lg hL hx hy).2 h')⟩
/-- `m` is `0` or one of the components with property `P`, and it is the largest one. -/
def MaxOf (T : Ordinal.{0}) (n : ℕ) (P : Tt → Prop) (m : CT) : Prop := (m = zero ∨ P (e m)) ∧ Lg T n (e m) ∧ (e m).isO ∧ ∀ d, P d → Ct.val T d ≤ Ct.val T (e m)
theorem MaxOf.max (hL : Large T) {P Q R : Tt → Prop} (h : MaxOf T n P x) (h' : MaxOf T n Q y) (hR : ∀ d, R d ↔ P d ∨ Q d) : MaxOf T n R (max' x y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := h'
  obtain ⟨m1, m2⟩ := max'_le hL h2 k2
  refine ⟨?_, ?_, ?_, fun d hd => ((hR d).1 hd).elim (fun h => (h4 d h).trans m1) fun h => (k4 d h).trans m2⟩
  · rcases max'_or x y with e | e <;> rw [e]
    exacts [h1.imp id fun h => (hR _).2 (Or.inl h), k1.imp id fun h => (hR _).2 (Or.inr h)]
  · rcases max'_or x y with e | e <;> rw [e] <;> assumption
  · rcases max'_or x y with e | e <;> rw [e] <;> assumption
theorem maxOf_zero {P : Tt → Prop} (h : ∀ d, ¬ P d) : MaxOf T n P zero := ⟨Or.inl rfl, trivial, trivial, fun d hd => (h d hd).elim⟩
/-- `comp θ x` is the largest component of `x` below `θ`. -/
theorem comp_max (hL : Large T) (hθ : Lg T n (e θ)) : ∀ x, Lg T n (e x) → MaxOf T n (fun d => Nd T (Ct.val T (e θ)) (e x) d ∧ Ct.val T d < Ct.val T (e θ)) (comp θ x)
  | zero, _ => maxOf_zero fun d h => h.1
  | C a b, h => by
    have h1 := comp_max hL hθ a h.1; have h2 := comp_max hL hθ b h.2.1
    unfold comp
    split
    · rename_i h0; subst h0
      refine ⟨h2.1.imp id fun h => ⟨Or.inl ⟨rfl, h.1⟩, h.2⟩, h2.2.1, h2.2.2.1, fun d hd => h2.2.2.2 d ⟨?_, hd.2⟩⟩
      rcases hd.1 with h | h
      exacts [h.2, absurd rfl h.1]
    · rename_i h0
      have h0' : e a ≠ .oo := fun h => h0 (e_iff.2 h)
      split
      · rename_i hl
        have hl := (lt_lg hL h hθ).1 hl
        refine ⟨Or.inr ⟨Or.inr ⟨h0', Or.inl rfl⟩, hl⟩, h, trivial, fun d hd => ?_⟩
        rcases hd.1 with h | ⟨_, rfl | h⟩
        exacts [absurd h.1 h0', le_rfl, absurd hl h.1.not_lt]
      · rename_i hl
        have hl : ¬ Ct.val T (e (C a b)) < Ct.val T (e θ) := fun h' => hl ((lt_lg hL h hθ).2 h')
        refine h1.max hL h2 fun d => ⟨?_, ?_⟩
        · rintro ⟨h | ⟨_, rfl | h⟩, h'⟩
          exacts [absurd h.1 h0', absurd h' hl, h.2.imp (fun h => ⟨h, h'⟩) fun h => ⟨h, h'⟩]
        · rintro (h | h)
          exacts [⟨Or.inr ⟨h0', Or.inr ⟨not_lt.1 hl, Or.inl h.1⟩⟩, h.2⟩, ⟨Or.inr ⟨h0', Or.inr ⟨not_lt.1 hl, Or.inr h.1⟩⟩, h.2⟩]
  | add a b c, h => by
    have h1 := comp_max hL hθ a h.1; have h2 := comp_max hL hθ b h.2.1; have h3 := comp_max hL hθ c h.2.2.1
    unfold comp
    refine h1.max hL (h2.max hL h3 fun d => Iff.rfl) fun d => ⟨?_, ?_⟩
    · rintro ⟨h | h | h, h'⟩
      exacts [Or.inl ⟨h, h'⟩, Or.inr (Or.inl ⟨h, h'⟩), Or.inr (Or.inr ⟨h, h'⟩)]
    · rintro (h | h | h)
      exacts [⟨Or.inl h.1, h.2⟩, ⟨Or.inr (Or.inl h.1), h.2⟩, ⟨Or.inr (Or.inr h.1), h.2⟩]
theorem crit_max (hL : Large T) (h : Lg T n (e (C a b))) (h0 : e a ≠ .oo) :
    MaxOf T n (fun d => d = e b ∨ Kn T (e (C a b)) d) (crit (C a b)) := by
  have h1 := comp_max hL h a h.1; have h2 := comp_max hL h b h.2.1
  have h3 : MaxOf T n (fun d => d = e b) b := ⟨Or.inr rfl, h.2.1, h.2.2.1, fun d hd => by rw [hd]⟩
  unfold crit
  refine h3.max hL (h1.max hL h2 fun d => Iff.rfl) fun d => or_congr Iff.rfl ?_
  refine (kn_iff (T := T) (a := e a) (b := e b) h0).trans ⟨?_, ?_⟩
  · rintro ⟨h | h, h'⟩; exacts [Or.inl ⟨h, h'⟩, Or.inr ⟨h, h'⟩]
  · rintro (h | h); exacts [⟨Or.inl h.1, h.2⟩, ⟨Or.inr h.1, h.2⟩]
theorem crit_lt_lg (hL : Large T) (h : Lg T n (e (C a b))) (h0 : e a ≠ .oo) : Ct.val T (e (crit (C a b))) < Ct.val T (e (C a b)) := by
  rcases (crit_max hL h h0).1 with h1 | h1 | h1
  · rw [h1]; exact (Ordinal.zero_le _).trans_lt (lt_arg hL h)
  · rw [h1]; exact lt_arg hL h
  · exact h1.2

/-- `fit a x` is the least second argument for `C(a, x)`. -/
theorem fit_lg (hL : Large T) (ha : Lg T n (e a)) (hn : Ct.val T (e a) < twr T n) : ∀ N : ℕ, ∀ x : CT, x.sz ≤ N → Lg T n (e x) → (e x).isO →
    Lg T n (e (fit a x)) ∧ (e (fit a x)).isO ∧ Ct.val T (e (fit a x)) = nb T (Ct.val T (e a)) (Ct.val T (e x)) := by
  intro N
  induction N with
  | zero => intro x h; have := x.sz_pos; omega
  | succ N ih =>
  intro x hN hx hO
  have hμ := ha.ex hL
  have xT := hx.ltT hL hO
  cases x with
  | add _ _ _ => exact hO.elim
  | zero => unfold fit; exact ⟨trivial, trivial, (Ordinal.le_zero.1 (nb_mem hL hμ xT).2).symm⟩
  | C z d =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := id hx
    have hsz := hN
    simp only [sz] at hN
    have hd := lt_arg hL hx
    have dT := g2.ltT hL g3
    obtain ⟨i1, i2, i3⟩ := ih d (by omega) g2 g3
    unfold fit
    split
    · rename_i hl
      have hl := (least_iff hL ha hx hO).1 hl
      obtain ⟨l1, l2⟩ := Lst.nb hL hμ xT
      exact ⟨hx, hO, Lst.uniq hL hl l1 l2.symm⟩
    rename_i hl
    have self : nb T (Ct.val T (e a)) (Ct.val T (e (C z d))) ≠ Ct.val T (e (C z d)) := fun h => hl ((least_iff hL ha hx hO).2 (by
      have := (Lst.nb hL hμ xT).1; rwa [h] at this))
    split
    · rename_i h0; subst h0
      refine ⟨i1, i2, i3.trans (nb_eq hL hμ xT hd.le ?_).symm⟩
      have hμ0 : Ct.val T (e a) ≠ 0 := fun h => self (nb_self hL hμ xT fun β hβ => by rw [h, C_zero]; exact Order.succ_le_of_lt hβ)
      show Ct.val T (.cons .oo (e d)) < _
      rw [val_succ hL]
      exact (C_limit hL hμ hμ0 dT).succ_lt (C_mem hL hμ dT).1
    rename_i h0
    have h0' : e z ≠ .oo := fun h => h0 (e_iff.2 h)
    obtain ⟨l1, l2⟩ := Lst.nb hL hμ dT
    have hC : Lg T n (e (C a (fit a d))) := ⟨ha, i1, i2, hn, by rw [i3]; exact l1⟩
    have vC : Ct.val T (e (C a (fit a d))) = Single.C T (Ct.val T (e a)) (Ct.val T (e d)) := by
      show Single.C T (Ct.val T (e a)) (Ct.val T (e (fit a d))) = _; rw [i3]; exact l2
    split
    · rename_i h1
      have h1 := (lt_lg hL hx hC).1 h1
      rw [vC] at h1
      exact ⟨i1, i2, i3.trans (nb_eq hL hμ xT hd.le h1).symm⟩
    · rename_i h1
      have h1 : Single.C T (Ct.val T (e a)) (Ct.val T (e d)) ≤ Ct.val T (e (C z d)) := by
        rw [← vC]; exact not_lt.1 fun h' => h1 ((lt_lg hL hx hC).2 h')
      obtain ⟨-, m1, m2, m3⟩ := crit_max hL hx h0'
      have m4 := crit_lt_lg hL hx h0'
      have msz := crit_sz z d
      obtain ⟨k1, k2, k3⟩ := ih (crit (C z d)) (by omega) m1 m2
      refine ⟨k1, k2, k3.trans (nb_eq hL hμ xT m4.le ?_).symm⟩
      -- `C(a, crit x)` is above `x`
      have ez := g1.ex hL
      have mT := m1.ltT hL m2
      obtain ⟨u1, u2, _⟩ := C_mem hL hμ dT
      rcases h1.eq_or_lt with h1 | h1
      · exact absurd (nb_self hL hμ xT fun β hβ => by rw [← h1] at hβ ⊢; exact C_le_val hL hμ dT hβ) self
      rcases lt_trichotomy (Ct.val T (e a)) (Ct.val T (e z)) with h2 | h2 | h2
      · exact absurd (nb_self hL hμ xT fun β hβ => (C_closed hL ez dT h2 (u2.mono hL.one h1.le) hβ).le) self
      · exact absurd h1 (by rw [h2]; exact lt_irrefl _)
      · have cz := (C_mem hL ez dT).2.1
        have hq := (C_mem hL hμ mT).1
        have h5 : Co T (Single.C T (Ct.val T (e a)) (Ct.val T (e (crit (C z d))))) (Ct.val T (e z)) :=
          co_in hL xT.le g1 cz fun c hc hc' => (m3 c (Or.inr ((kn_iff h0').2 ⟨Or.inl hc, hc'⟩))).trans_lt hq
        have h6 := C_closed hL hμ mT h2 h5 hq
        rwa [← C_const hL ez mT (m3 _ (Or.inl rfl)) m4] at h6
/-- The level can be chosen such that `C(a, ·)` has a term. -/
theorem lg3 (hL : Large T) (ha : legal a = true) (hx : legal x = true) : ∃ n, Lg T n (e a) ∧ Lg T n (e x) ∧ Ct.val T (e a) < twr T n := by
  obtain ⟨i, h1, h2⟩ := lg2 hL ha hx
  obtain ⟨k, hk⟩ := ex_tw hL (h1.ex hL)
  exact ⟨max i k, lg_mono hL (le_max_left _ _) h1, lg_mono hL (le_max_left _ _) h2, hk.trans_le (twr_mono hL (le_max_right _ _))⟩
theorem mk_spec (hL : Large T) (ha : legal a = true) (hx : legal x = true) (hO : x.isAdd = false) : legal (mk a x) = true ∧ (mk a x).val T = Single.C T (a.val T) (x.val T) := by
  obtain ⟨n, h1, h2, h3⟩ := lg3 hL ha hx
  have hO' := isO_e.2 hO
  obtain ⟨k1, k2, k3⟩ := fit_lg hL h1 h3 _ x le_rfl h2 hO'
  obtain ⟨l1, l2⟩ := Lst.nb hL (h1.ex hL) (h2.ltT hL hO')
  refine ⟨(legal_iff_lg hL _).2 ⟨n, h1, k1, k2, h3, by rw [k3]; exact l1⟩, ?_⟩
  rw [← val_e T a, ← val_e T x, ← l2, ← k3, ← val_e]; rfl
/-- **`mk a x` is a normal form.** -/
theorem mk_legal (hL : Large T) (ha : legal a = true) (hx : legal x = true) (hO : x.isAdd = false) : legal (mk a x) = true := (mk_spec hL ha hx hO).1
/-- **The value of `mk a x` is `C(a, x)`.** -/
theorem mk_val (hL : Large T) (ha : legal a = true) (hx : legal x = true) (hO : x.isAdd = false) : (mk a x).val T = Single.C T (a.val T) (x.val T) := (mk_spec hL ha hx hO).2
/-- The critical part is a legal term between the second argument and the value. -/
theorem crit_lt (hL : Large T) (h : legal (C a b) = true) (h0 : a ≠ zero) : legal (crit (C a b)) = true ∧ b.val T ≤ (crit (C a b)).val T ∧ (crit (C a b)).val T < (C a b).val T := by
  obtain ⟨n, hn⟩ := (legal_iff_lg hL _).1 h
  have h0' : e a ≠ .oo := fun h => h0 (e_iff.2 h)
  obtain ⟨-, m1, m2, m3⟩ := crit_max hL hn h0'
  refine ⟨(legal_iff_lg hL _).2 ⟨n, m1⟩, ?_, ?_⟩
  · rw [← val_e, ← val_e]; exact m3 _ (Or.inl rfl)
  · rw [← val_e, ← val_e]; exact crit_lt_lg hL hn h0'
end CT
end ROCF
