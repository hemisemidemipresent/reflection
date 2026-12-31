import ReflectionOCF.Single.Upper.Climb

/-!
# Terms above `T`: last exponents, last monomials, and intermediate terms

`lxT`: the last exponent. `SnI y e z`: `z = y + e` with `e` the last monomial of `z`. `dfi_tree`: for `ζ < ξ`, the coefficients of `ζ` are bounded by those of `ξ`, or the last exponent of `ζ` is smaller, or
there is `σ` with `ζ < σ < ξ`, whose coefficients are bounded by those of `ξ` and are finite successors of `0` or of coefficients of `ζ`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {n : ℕ} {x y z e a b c d v t : Tt} {θ κ κ' s : Ordinal.{0}}

def lxT : Tt → Tt
  | ps a b oo => a
  | ps _ _ c => lxT c
  | _ => oo
theorem lxT_ps0 : lxT (ps a b oo) = a := rfl
theorem lxT_ps (h : c ≠ oo) : lxT (ps a b c) = lxT c := by cases c <;> first | exact absurd rfl h | rfl
theorem lxT_cf : ∀ {x c}, Cf (lxT x) c → Cf x c
  | ps a b c', c, h => by
    by_cases h0 : c' = oo
    · subst h0; exact Or.inl h
    · rw [lxT_ps h0] at h; exact Or.inr (Or.inr (lxT_cf h))
theorem lxT_sz : ∀ {x}, x ≠ oo → Lg T n x → (lxT x).sz < x.sz
  | oo, h, _ => absurd rfl h
  | cons a b, _, _ => by show 1 < _; have := a.sz_pos; have := b.sz_pos; simp only [Nt.Tt.sz]; omega
  | ps a b c, _, h => by
    by_cases h0 : c = oo
    · subst h0; rw [lxT_ps0]; simp only [Nt.Tt.sz]; omega
    · rw [lxT_ps h0]; have := lxT_sz h0 h.2.2.1; simp only [Nt.Tt.sz]; omega
theorem lxT_lg : ∀ {x}, Lg T n x → Lg T n (lxT x)
  | oo, _ => trivial
  | cons _ _, _ => trivial
  | ps a b c, h => by
    by_cases h0 : c = oo
    · subst h0; exact h.1
    · rw [lxT_ps h0]; exact lxT_lg h.2.2.1

inductive SnI : Tt → Tt → Tt → Prop
  | c {a b} : SnI oo (cons a b) (cons a b)
  | m {a b} : SnI oo (ps a b oo) (ps a b oo)
  | s {a b c y e} : c ≠ oo → SnI y e c → SnI (ps a b y) e (ps a b c)
/-- `e = T^a·b`. -/
def MoI (a b e : Tt) : Prop := (e.isO ∧ e ≠ oo ∧ a = oo ∧ b = e) ∨ e = ps a b oo
/-- Finite successors. -/
def su (b : Tt) : ℕ → Tt
  | 0 => b
  | k + 1 => cons oo (su b k)
theorem su_nd {k : ℕ} : Nd T θ (su c k) d ↔ Nd T θ c d := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => exact ⟨fun h => h.elim (fun h => ih.1 h.2) fun h => absurd rfl h.1, fun h => Or.inl ⟨rfl, ih.2 h⟩⟩

theorem sn_dec : ∀ {x}, Lg T n x → x ≠ oo → ∃ y e, SnI y e x
  | oo, _, h => absurd rfl h
  | cons a b, _, _ => ⟨_, _, .c⟩
  | ps a b c, h, _ => by
    by_cases h0 : c = oo
    · subst h0; exact ⟨_, _, .m⟩
    · obtain ⟨y, e, h1⟩ := sn_dec h.2.2.1 h0; exact ⟨_, _, .s h0 h1⟩
theorem sn_val (h : SnI y e z) : val T z = val T y + val T e := by
  induction h with
  | c => exact (zero_add _).symm
  | m => exact (zero_add _).symm
  | s _ _ ih => show _ + _ = _ + _ + _; rw [ih, add_assoc]
theorem sn_sz (h : SnI y e z) : y.sz < z.sz := by
  induction h with
  | @c a b => show 1 < _; have := a.sz_pos; simp only [Nt.Tt.sz]; omega
  | @m a b => show 1 < _; have := a.sz_pos; simp only [Nt.Tt.sz]; omega
  | s _ _ ih => simp only [Nt.Tt.sz]; omega
theorem sn_cf (h : SnI y e z) : ∀ d, Cf y d ∨ Cf e d → Cf z d := by
  induction h with
  | c => exact fun d h => h.elim (fun h => h.elim) id
  | m => exact fun d h => h.elim (fun h => h.elim) id
  | s _ _ ih =>
    rintro d ((h | h | h) | h)
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (ih d (Or.inl h))), Or.inr (Or.inr (ih d (Or.inr h)))]
theorem sn_mo (h : SnI y e z) : ∃ a b, MoI a b e := by
  induction h with
  | c => exact ⟨oo, _, Or.inl ⟨trivial, (fun h => by cases h), rfl, rfl⟩⟩
  | m => exact ⟨_, _, Or.inr rfl⟩
  | s _ _ ih => exact ih

section
variable (hL : Large T)
include hL
theorem lxT_val : ∀ {x}, Lg T n x → val T (lxT x) = lx T (val T x)
  | oo, _ => lx_zero.symm
  | cons a b, h => by
    have := lx_mul hL.one (a := 0) (h.pos hL fun h => by cases h) (h.ltT hL trivial)
    rw [opow_zero, one_mul] at this; exact this.symm
  | ps a b c, h => by
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h
    by_cases h0 : c = oo
    · subst h0
      show val T a = lx T (_ + 0)
      rw [add_zero, lx_mul hL.one (g2.pos hL g5) (g2.ltT hL g6)]
    · rw [lxT_ps h0, lxT_val g3]
      exact (lx_add hL.one (val_ne hL g3 h0) g7).symm
theorem lxT_lt (h : Lg T n x) (h0 : x ≠ oo) : val T (lxT x) < val T x := by
  rw [lxT_val hL h]; exact G.lx_lt hL.one (h.ex hL) (val_ne hL h h0)
theorem sn_lg (h : SnI y e z) : Lg T n z → Lg T n y ∧ Lg T n e ∧ e ≠ oo := by
  induction h with
  | c => exact fun h => ⟨trivial, h, fun h => by cases h⟩
  | m => exact fun h => ⟨trivial, h, fun h => by cases h⟩
  | s h0 h ih =>
    rintro ⟨g1, g2, g3, g4, g5, g6, g7⟩
    obtain ⟨h1, h2, h3⟩ := ih g3
    exact ⟨⟨g1, g2, h1, g4, g5, g6, lt_of_le_of_lt (by rw [sn_val h]; exact le_add_right _ _) g7⟩, h2, h3⟩
theorem sn_lt (h : SnI y e z) (hz : Lg T n z) : val T y < val T z := by
  obtain ⟨_, h2, h3⟩ := sn_lg hL h hz
  rw [sn_val h]; exact lt_add_of_pos_right _ (h2.pos hL h3)
theorem sn_mid (h : SnI y e z) : ∀ {x}, Lg T n z → Lg T n x → val T y < val T x → val T x < val T z → ∃ x' e', SnI x' e' x ∧ val T e' < val T e ∧ val T y ≤ val T x' := by
  have base : ∀ {x e}, Lg T n x → val T (oo : Tt) < val T x → val T x < val T e → ∃ x' e', SnI x' e' x ∧ val T e' < val T e ∧ val T (oo : Tt) ≤ val T x' := by
    intro x e hx h1 h2
    obtain ⟨x', e', h3⟩ := sn_dec hx (fun h => by subst h; exact lt_irrefl _ h1)
    exact ⟨x', e', h3, lt_of_le_of_lt (by rw [sn_val h3]; exact le_add_left _ _) h2, Ordinal.zero_le _⟩
  induction h with
  | c => exact fun _ hx h1 h2 => base hx h1 h2
  | m => exact fun _ hx h1 h2 => base hx h1 h2
  | @s a b c y e h0 h ih =>
    intro x hz hx h1 h2
    have hy := (sn_lg hL (.s (a := a) (b := b) h0 h) hz).1
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hz
    have hT := (lg_basic hL hy).2.2.2 (fun h => h)
    cases x with
    | oo => exact absurd h1 (Ordinal.not_lt_zero _)
    | cons a' b' => exact absurd (hT.trans_lt h1) (hx.ltT hL trivial).not_lt
    | ps a' b' c0 =>
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hx
      have b0 := g2.pos hL g5; have bT := g2.ltT hL g6; have b0' := k2.pos hL k5; have bT' := k2.ltT hL k6
      have r1 := (step_lt hL.one b0 bT hy.2.2.2.2.2.2 b0' bT' k7).1 h1
      have r2 := (step_lt hL.one b0' bT' k7 b0 bT g7).1 h2
      obtain ⟨e1, e2, l1, l2⟩ : val T a = val T a' ∧ val T b = val T b' ∧ val T y < val T c0 ∧ val T c0 < val T c := by
        rcases r1 with r1 | ⟨e1, r1 | ⟨e2, r1⟩⟩ <;> rcases r2 with r2 | ⟨e3, r2 | ⟨e4, r2⟩⟩
        · exact absurd r1 r2.not_lt
        · exact absurd e3 r1.ne'
        · exact absurd e3 r1.ne'
        · exact absurd e1 r2.ne'
        · exact absurd r1 r2.not_lt
        · exact absurd e4 r1.ne'
        · exact absurd e1 r2.ne'
        · exact absurd e2 r2.ne'
        · exact ⟨e1, e2, r1, r2⟩
      obtain rfl := val_inj hL g1 k1 e1
      obtain rfl := val_inj hL g2 k2 e2
      obtain ⟨x', e', h3, h4, h5⟩ := ih g3 k3 l1 l2
      exact ⟨_, _, .s (fun h => by subst h; exact absurd l1 (Ordinal.not_lt_zero _)) h3, h4, (add_le_add_iff_left _).2 h5⟩
    | kk => exact hx.elim
    | w _ => exact hx.elim
    | nx _ => exact hx.elim
theorem mo_val (he : Lg T n e) (h : MoI a b e) : Lg T n a ∧ Lg T n b ∧ b.isO ∧ b ≠ oo ∧ val T e = T ^ val T a * val T b ∧ (Cf e b ∧ ∀ c, Cf a c → Cf e c) := by
  rcases h with ⟨h1, h2, rfl, rfl⟩ | rfl
  · exact ⟨trivial, he, h1, h2, by show _ = T ^ (0 : Ordinal) * _; rw [opow_zero, one_mul], cf_self h1 h2, fun c h => h.elim⟩
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := he
    exact ⟨g1, g2, g6, g5, add_zero _, Or.inr (Or.inl rfl), fun c h => Or.inl h⟩
theorem mo_lt {a' b' e' : Tt} (he : Lg T n e) (h : MoI a b e) (he' : Lg T n e') (h' : MoI a' b' e') (hlt : val T e' < val T e) :
    val T a' < val T a ∨ (a' = a ∧ val T b' < val T b) := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := mo_val hL he h
  obtain ⟨k1, k2, k3, k4, k5, _⟩ := mo_val hL he' h'
  have := (step_lt hL.one (k2.pos hL k4) (k2.ltT hL k3) (Tpos hL.one _) (h2.pos hL h4) (h2.ltT hL h3) (Tpos hL.one _)).1 (by rw [add_zero, add_zero, ← h5, ← k5]; exact hlt)
  rcases this with h | ⟨e, h | h⟩
  exacts [Or.inl h, Or.inr ⟨val_inj hL k1 h1 e, h⟩, absurd h.2 (lt_irrefl _)]
theorem su_lg (h : Lg T n b) (hb : b.isO) : ∀ k, Lg T n (su b k) ∧ (su b k).isO
  | 0 => ⟨h, hb⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := su_lg h hb k
    exact ⟨⟨trivial, h1, h2, Ordinal.pos_iff_ne_zero.2 (twr_ne hL n), (lst_iff hL (a := oo) trivial h1 h2).2 (Or.inr (Or.inl rfl))⟩, trivial⟩
omit hL in
theorem su_ne {k : ℕ} (h : b ≠ oo) : su b k ≠ oo := by cases k <;> [exact h; exact fun h => by cases h]
theorem su_ge (h : Lg T n b) (hb : b.isO) : ∀ k, val T b ≤ val T (su b k)
  | 0 => le_rfl
  | k + 1 => (su_ge h hb k).trans (lt_arg hL (su_lg hL h hb (k + 1)).1).le
theorem dfi_tree {ζ ξ : Tt} (h1 : Lg T n ζ) (h2 : Lg T n ξ) (hlt : val T ζ < val T ξ) : (∀ c, Cf ζ c → ∃ c', Cf ξ c' ∧ val T c ≤ val T c') ∨ lx T (val T ζ) < lx T (val T ξ) ∨
    ∃ σ, Lg T n σ ∧ val T ζ < val T σ ∧ val T σ < val T ξ ∧ ∀ c, Cf σ c → (∃ c', Cf ξ c' ∧ val T c ≤ val T c') ∧ ∃ c' k, (c' = oo ∨ Cf ζ c') ∧ c = su c' k := by
  obtain ⟨ρ, γ, q, e, k1, k2, k3, k4, k5, k6, k7⟩ := dec hL.one hL.limit (h2.ex hL) (h1.ex hL) hlt
  have low := k7 {y | ∃ c', Cf ξ c' ∧ y ≤ val T c'} (fun x ⟨c', h, h'⟩ y hy _ => ⟨c', h, hy.trans h'⟩) ((g_cf hL h2).2 fun c hc => ⟨c, hc, le_rfl⟩)
  by_cases hq : q = 0
  · subst hq
    rw [add_zero] at e
    exact Or.inl ((g_cf hL h1).1 (by rw [e]; exact low.1))
  rcases k2.lt_or_eq with k2 | k2
  swap
  · exact Or.inr (Or.inl (by rw [← k2, k3]; exact k4 hq))
  refine Or.inr (Or.inr ?_)
  have oL : Lg T n oo := trivial
  have cO : ∀ {c'}, (c' = oo ∨ Cf ζ c') → Lg T n c' ∧ c'.isO := fun h => h.elim (fun h => by subst h; exact ⟨trivial, trivial⟩) fun h => ⟨(cf_lg h1 h).1, (cf_lg h1 h).2.1⟩
  have hG := k6 (val T '' {t | t ≠ oo ∧ ∃ c' k, (c' = oo ∨ Cf ζ c') ∧ t = su c' k}) ⟨⟨cons oo oo, ⟨(fun h => by cases h), oo, 1, Or.inl rfl, rfl⟩, by rw [val_succ hL]; exact Ordinal.succ_zero⟩, ?_⟩
    ((g_cf hL h1).2 fun c hc => ⟨c, ⟨(cf_lg h1 hc).2.2, c, 0, Or.inr hc, rfl⟩, rfl⟩)
  swap
  · rintro _ ⟨t, ⟨h3, c', k, h4, rfl⟩, rfl⟩ _
    exact ⟨su c' (k + 1), ⟨(fun h => by cases h), c', k + 1, h4, rfl⟩, val_succ hL _⟩
  obtain ⟨σ, s1, s2, s3⟩ := tree_of (n := n) (by
    rintro c ⟨h3, c', k, h4, rfl⟩
    obtain ⟨h5, h6⟩ := cO h4
    exact ⟨(su_lg hL h5 h6 k).1, (su_lg hL h5 h6 k).2, h3⟩) hG
  refine ⟨σ, s1, by rw [e, s2]; exact (add_lt_add_iff_left _).2 k1, by rw [s2]; exact k2, fun c hc => ⟨(g_cf hL s1).1 (by rw [s2]; exact low.2) c hc, (s3 c hc).2⟩⟩
end
end ROCF.Single.Ct
