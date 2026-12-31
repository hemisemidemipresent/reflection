import ReflectionOCF.Single.Upper.OrderDefinable

/-!
# The recursive relation is the order
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt Dr Dc S3 Sb3 Clo rec3 Is dc_is dc_isO)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {T : Ordinal.{0}} {n : ℕ} {x y a b c d s t : Tt} {a' b' c' : Tt} {S : Tt → Tt → Tt → Prop}

theorem lc_cc : Lc S (cons a b) (cons a' b') ↔ (S oo a a' ∧ S oo b (cons a' b') ∧ S kk (cons a' b') a) ∨ (a = a' ∧ S oo b b') ∨ (S oo a' a ∧ ¬ (S oo b' (cons a b) ∧ S kk (cons a b) a')) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, rfl, rfl, e, e', h⟩)
    · cases h
    · cases h
    · cases h
    · cases e; cases e'; exact h
  · exact fun h => Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, h⟩))
theorem lc_pp : Lc S (ps a b c) (ps a' b' c') ↔ (S oo a a' ∨ (a = a' ∧ (S oo b b' ∨ (b = b' ∧ S oo c c')))) := by
  constructor
  · rintro (⟨h, _⟩ | ⟨⟨_, _, h⟩, _⟩ | ⟨_, _, _, _, _, _, _, rfl, e, e', h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩)
    · cases h
    · cases h
    · cases e; cases e'; exact h
    · cases h
  · exact fun h => Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, h⟩))
theorem lc_o : ¬ Lc S x oo := by
  rintro (⟨_, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩)
  · exact h rfl
  all_goals cases h
theorem lc_pc : ¬ Lc S (ps a b c) (cons a' b') := by
  rintro (⟨h, _⟩ | ⟨⟨_, _, h⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩) <;> cases h
theorem uc_c {κ : Tt} : Uc S κ s (cons a b) ↔ (S oo (cons a b) κ ∨ ((S κ s a ∧ (Cn a → S oo a s)) ∧ S κ s b)) := by
  constructor
  · rintro (h | ⟨_, _, _, rfl, e, h⟩ | ⟨_, _, _, _, _, h, _⟩)
    · cases h
    · cases e; exact h
    · cases h
  · exact fun h => Or.inr (Or.inl ⟨_, _, _, rfl, rfl, h⟩)
theorem uc_p {κ : Tt} : Uc S κ s (ps a b c) ↔ (S κ s a ∧ (Cn a → S oo a s)) ∧ (S oo b s ∧ S κ s b) ∧ S κ s c ∧ (Cn c → S oo c s) := by
  constructor
  · rintro (h | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, rfl, e, h⟩)
    · cases h
    · cases h
    · cases e; exact h
  · exact fun h => Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, h⟩)
theorem cc_c {κ : Tt} (hκ : Cn κ) : Cc S κ (cons a b) ↔ S κ (cons a b) (cons a b) := by
  constructor
  · rintro ⟨_, h | ⟨_, h⟩ | ⟨_, _, _, _, _, h, _⟩⟩
    · cases h
    · exact h
    · cases h
  · exact fun h => ⟨hκ, Or.inr (Or.inl ⟨⟨_, _, rfl⟩, h⟩)⟩
theorem cc_p {κ : Tt} (hκ : Cn κ) : Cc S κ (ps a b c) ↔ S kk κ a ∧ S κ b b ∧ S kk κ c := by
  constructor
  · rintro ⟨_, h | ⟨⟨_, _, h⟩, _⟩ | ⟨_, _, _, _, rfl, e, h⟩⟩
    · cases h
    · cases h
    · cases e; exact h
  · exact fun h => ⟨hκ, Or.inr (Or.inr ⟨_, _, _, _, rfl, rfl, h⟩)⟩

/-- All coefficients are in the hull and `< s`. -/
def AL (T : Ordinal.{0}) (κ s x : Tt) : Prop := ∀ c, Cf x c → val T c ∈ H T (val T s) (Iio (val T κ)) ∧ val T c < val T s
def UU (T : Ordinal.{0}) (κ s x : Tt) : Prop := (x.isO → val T x ∈ H T (val T s) (Iio (val T κ))) ∧ (¬ x.isO → AL T κ s x)
theorem al_iff (hL : Large T) {κ : Tt} (h : Lg T n x) : AL T κ s x ↔ UU T κ s x ∧ (Cn x → val T x < val T s) := by
  cases x with
  | oo => exact ⟨fun _ => ⟨⟨fun _ => h_zero hL.one, fun h => absurd trivial h⟩, fun ⟨_, _, h⟩ => by cases h⟩, fun _ c h => h.elim⟩
  | cons a b =>
    refine ⟨fun h' => ⟨⟨fun _ => (h' _ rfl).1, fun h => absurd trivial h⟩, fun _ => (h' _ rfl).2⟩, fun h' c hc => ?_⟩
    obtain rfl : c = cons a b := hc
    exact ⟨h'.1.1 trivial, h'.2 ⟨_, _, rfl⟩⟩
  | ps a b c => exact ⟨fun h' => ⟨⟨fun h => h.elim, fun _ => h'⟩, fun ⟨_, _, h⟩ => by cases h⟩, fun h' => h'.1.2 fun h => h⟩
  | _ => exact h.elim

theorem pr_ok (hL : Large T) {P : Tt → Tt → Tt → Prop} (hP : ∀ a b c, P a b c ↔ Ph P a b c) : ∀ N t x y, rk t x y = N → Lg T n x → Lg T n y →
    (t = oo → (P t x y ↔ val T x < val T y)) ∧ (t = kk → Cn x → (P t x y ↔ Co T (val T x) (val T y))) ∧ (Cn t → Lg T n t → x.isO → (P t x y ↔ UU T t x y)) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro t x y hN hx hy
  have L : ∀ a b, 2 * (pw a + pw b) < N → Lg T n a → Lg T n b → (P oo a b ↔ val T a < val T b) := fun a b h h1 h2 => (ih _ h oo a b rfl h1 h2).1 rfl
  have K : ∀ a b, 2 * (2 * pw b + pw a) + 2 < N → Cn a → Lg T n a → Lg T n b → (P kk a b ↔ Co T (val T a) (val T b)) := fun a b h h0 h1 h2 => (ih _ h kk a b rfl h1 h2).2.1 rfl h0
  have U : ∀ κ s b, Cn κ → 2 * (pw b + pw κ + pw s) + 1 < N → Lg T n κ → Lg T n s → s.isO → Lg T n b → (P κ s b ↔ UU T κ s b) := fun κ s b h0 h h1 h2 h3 h4 =>
    (ih _ (by rw [rk_c h0]; exact h) κ s b rfl h2 h4).2.2 h0 h1 h3
  have T0 := hL.limit.pos
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hN : 2 * (pw x + pw y) = N := hN
    rw [hP]
    have e1 : Ph P oo x y ↔ Lc P x y := ⟨fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨⟨_, _, h⟩, _⟩ <;> [exact h; cases h; cases h], fun h => Or.inl ⟨rfl, h⟩⟩
    rw [e1]
    cases y with
    | oo => exact ⟨fun h => absurd h lc_o, fun h => absurd h (Ordinal.not_lt_zero _)⟩
    | cons a' b' =>
      cases x with
      | oo => exact ⟨fun _ => hy.pos hL fun h => (by cases h), fun _ => Or.inl ⟨rfl, fun h => by cases h⟩⟩
      | cons a b =>
        have p1 := pw_c a b; have p2 := pw_c a' b'; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos a'; have q4 := pw_pos b'
        rw [lc_cc, lt_cc hL hx hy, L a a' (by omega) hx.1 hy.1, L b _ (by omega) hx.2.1 hy, K _ a (by omega) ⟨_, _, rfl⟩ hy hx.1, L b b' (by omega) hx.2.1 hy.2.1, L a' a (by omega) hy.1 hx.1,
          L b' _ (by omega) hy.2.1 hx, K _ a' (by omega) ⟨_, _, rfl⟩ hx hy.1]
      | ps a b c => exact ⟨fun h => absurd h lc_pc, fun h => absurd ((lg_basic hL hx).2.2.2 (fun h => h)) (h.trans (hy.ltT hL trivial)).not_le⟩
      | _ => exact hx.elim
    | ps a' b' c' =>
      cases x with
      | oo => exact ⟨fun _ => hy.pos hL fun h => (by cases h), fun _ => Or.inl ⟨rfl, fun h => by cases h⟩⟩
      | cons a b => exact ⟨fun _ => (hx.ltT hL trivial).trans_le ((lg_basic hL hy).2.2.2 fun h => h), fun _ => Or.inr (Or.inl ⟨⟨_, _, rfl⟩, _, _, _, rfl⟩)⟩
      | ps a b c =>
        have p1 := pw_p a b c; have p2 := pw_p a' b' c'; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos c
        obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hx
        obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hy
        have e : val T (ps a b c) < val T (ps a' b' c') ↔ _ := step_lt hL.one (g2.pos hL g5) (g2.ltT hL g6) g7 (k2.pos hL k5) (k2.ltT hL k6) k7
        rw [lc_pp, e, L a a' (by omega) g1 k1, L b b' (by omega) g2 k2, L c c' (by omega) g3 k3]
        have e1 : a = a' ↔ val T a = val T a' := ⟨fun h => by rw [h], val_inj hL g1 k1⟩
        have e2 : b = b' ↔ val T b = val T b' := ⟨fun h => by rw [h], val_inj hL g2 k2⟩
        rw [e1, e2]
      | _ => exact hx.elim
    | _ => exact hy.elim
  · rintro rfl hc
    have hN : 2 * (2 * pw y + pw x) + 2 = N := hN
    rw [hP]
    have e1 : Ph P kk x y ↔ Cc P x y := ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨⟨_, _, h⟩, _⟩ <;> [cases h; exact h; cases h], fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
    rw [e1]
    cases y with
    | oo => exact ⟨fun _ => .zero, fun _ => ⟨hc, Or.inl rfl⟩⟩
    | cons a b =>
      rw [cc_c hc, U x _ _ hc (by omega) hx hy trivial hy, co_cf hL hy]
      exact ⟨fun h c h' => by obtain rfl : c = cons a b := h'; exact h.1 trivial, fun h => ⟨fun _ => h _ rfl, fun h => absurd trivial h⟩⟩
    | ps a b c =>
      have p1 := pw_p a b c; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos c
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id hy
      rw [cc_p hc, K x a (by omega) hc hx k1, U x b b hc (by omega) hx k2 k6 k2, K x c (by omega) hc hx k3, co_cf hL hy, co_cf hL k1, co_cf hL k3]
      constructor
      · rintro ⟨h1, h2, h3⟩ d (hd | rfl | hd)
        exacts [h1 d hd, h2.1 k6, h3 d hd]
      · exact fun h => ⟨fun d hd => h d (Or.inl hd), ⟨fun _ => h b (Or.inr (Or.inl rfl)), fun h => absurd k6 h⟩, fun d hd => h d (Or.inr (Or.inr hd))⟩
    | _ => exact hy.elim
  · intro hc ht hO
    rw [rk_c hc] at hN
    have q0 := pw_pos t; have q0' := pw_pos x
    rw [hP]
    have e1 : Ph P t x y ↔ Uc P t x y := by
      constructor
      · obtain ⟨_, _, rfl⟩ := hc
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
        · cases h
        · cases h
        · exact h
      · exact fun h => Or.inr (Or.inr ⟨hc, h⟩)
    have tO : t.isO := by obtain ⟨_, _, rfl⟩ := hc; trivial
    have tT := (ht.ltT hL tO).le
    have A : ∀ a, pw a < pw y → Lg T n a → ((P t x a ∧ (Cn a → P oo a x)) ↔ AL T t x a) := fun a h h1 => by
      rw [al_iff hL h1, U t x a hc (by omega) ht hx hO h1, L a x (by omega) h1 hx]
    rw [e1]
    cases y with
    | oo => exact ⟨fun _ => ⟨fun _ => h_zero hL.one, fun h => absurd trivial h⟩, fun _ => Or.inl rfl⟩
    | cons a b =>
      have p1 := pw_c a b; have q1 := pw_pos a; have q2 := pw_pos b
      have eb : UU T t x b ↔ val T b ∈ H T (val T x) (Iio (val T t)) := ⟨fun h => h.1 hy.2.2.1, fun h => ⟨fun _ => h, fun h => absurd hy.2.2.1 h⟩⟩
      have ec : UU T t x (cons a b) ↔ val T (cons a b) ∈ H T (val T x) (Iio (val T t)) := ⟨fun h => h.1 trivial, fun h => ⟨fun _ => h, fun h => absurd trivial h⟩⟩
      rw [uc_c, L _ t (by omega) hy ht, A a (by omega) hy.1, U t x b hc (by omega) ht hx hO hy.2.1, eb, ec]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact H_sub hL.one h
        · exact h_C hL.one ((g_cf hL hy.1).2 h1) h2
      · intro h
        rcases lt_or_ge (val T (cons a b)) (val T t) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (hull_inv hL tT hy h1 h)
    | ps a b c =>
      have p1 := pw_p a b c; have q1 := pw_pos a; have q2 := pw_pos b; have q3 := pw_pos c
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id hy
      have eb : UU T t x b ↔ val T b ∈ H T (val T x) (Iio (val T t)) := ⟨fun h => h.1 k6, fun h => ⟨fun _ => h, fun h => absurd k6 h⟩⟩
      have ec : UU T t x (ps a b c) ↔ AL T t x (ps a b c) := ⟨fun h => h.2 fun h => h, fun h => ⟨fun h => h.elim, fun _ => h⟩⟩
      rw [uc_p, A a (by omega) k1, L b x (by omega) k2 hx, U t x b hc (by omega) ht hx hO k2, eb, A c (by omega) k3, ec]
      constructor
      · rintro ⟨h1, h2, h3⟩ d (hd | rfl | hd)
        exacts [h1 d hd, ⟨h2.2, h2.1⟩, h3 d hd]
      · exact fun h => ⟨fun d hd => h d (Or.inl hd), (h b (Or.inr (Or.inl rfl))).symm, fun d hd => h d (Or.inr (Or.inr hd))⟩
    | _ => exact hy.elim
/-- The order and coherence are definable. -/
theorem pr_ex (hL : Large T) (n : ℕ) : ∃ P : Tt → Tt → Tt → Prop, Dc 3 (fun v => P (v 0) (v 1) (v 2)) ∧
    (∀ x y, Lg T n x → Lg T n y → (P oo x y ↔ val T x < val T y)) ∧ ∀ x y, Cn x → Lg T n x → Lg T n y → (P kk x y ↔ Co T (val T x) (val T y)) := by
  obtain ⟨P, hP⟩ := fix3 Ph rk ph_loc
  refine ⟨P, rec3 Ph rk hP ?_ ph_loc, fun x y h h' => (pr_ok hL hP _ oo x y rfl h h').1 rfl, fun x y h0 h h' => (pr_ok hL hP _ kk x y rfl h h').2.1 rfl h0⟩
  unfold Ph Lc Cc Uc Cn Pn
  dr []

/-! ## Legality -/
/-- `x` has height at most `k`. -/
def hb : ℕ → Tt → Prop
  | 0, x => x = oo
  | k + 1, x => ∀ a b c, x = ps a b c → hb k a
theorem dc_hb : ∀ k, Dc 1 fun v => hb k (v 0)
  | 0 => by unfold hb; dr []
  | k + 1 => by have := dc_hb k; unfold hb; dr [this]
theorem hb_iff (hL : Large T) : ∀ k {x}, Lg T n x → (val T x < twr T k ↔ hb k x)
  | 0, x, h => by show val T x < 1 ↔ x = oo; rw [Ordinal.lt_one_iff_zero]; exact (h.eq_oo hL).symm
  | k + 1, x, h => by
    have lT : T ≤ twr T (k + 1) := by have := twr_mono hL (show 1 ≤ k + 1 by omega); rwa [twr_one] at this
    cases x with
    | oo => exact ⟨fun _ _ _ _ h => (by cases h), fun _ => Ordinal.pos_iff_ne_zero.2 (twr_ne hL _)⟩
    | cons a b => exact ⟨fun _ _ _ _ h => (by cases h), fun _ => (h.ltT hL trivial).trans_le lT⟩
    | ps a b c =>
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id h
      have := hb_iff hL k k1
      constructor
      · rintro h1 _ _ _ e; cases e
        exact this.1 ((opow_lt_opow_iff_right hL.one).1 ((le_step hL.one (k2.pos hL k5)).trans_lt h1))
      · exact fun h1 => (lt_succ_pow hL.one (k2.ltT hL k6) k7).trans_le (opow_le_opow_right T0' (Order.succ_le_of_lt (this.2 (h1 _ _ _ rfl))))
    | _ => exact h.elim
where T0' : 0 < T := hL.limit.pos
theorem dc_Lg (hL : Large T) (n : ℕ) : Dc 1 fun v => Lg T n (v 0) := by
  obtain ⟨P, d1, h1, h2⟩ := pr_ex hL n
  have dh := dc_hb n
  have key := rec3 (P := fun x _ _ => Lg T n x) (fun S x _ _ => x = oo ∨ (∃ a b, x = cons a b ∧ S a a a ∧ S b b b ∧ b.isO ∧ hb n a ∧ (b = oo ∨ a = oo ∨ ∃ z d o k, o = oo ∧ k = kk ∧ b = cons z d ∧ (z = a ∨ (P o a z ∧ P k b a)))) ∨
    ∃ a b c, x = ps a b c ∧ S a a a ∧ S b b b ∧ S c c c ∧ a ≠ oo ∧ b ≠ oo ∧ b.isO ∧ ∀ a' b' c' o, o = oo → c = ps a' b' c' → P o a' a) (fun x _ _ => x.sz) ?_ ?_ ?_
  · exact (key.sb ![0, 0, 0]).cg fun s v => Iff.rfl
  · intro x _ _
    cases x with
    | oo => exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
    | cons a b =>
      constructor
      · rintro ⟨g1, g2, g3, g4, g5⟩
        refine Or.inr (Or.inl ⟨a, b, rfl, g1, g2, g3, (hb_iff hL n g1).1 g4, ((lst_iff hL g1 g2 g3).1 g5).imp id (Or.imp id ?_)⟩)
        rintro ⟨z, d, rfl, h⟩
        exact ⟨z, d, _, _, rfl, rfl, rfl, h.imp id fun ⟨h3, h4⟩ => ⟨(h1 _ _ g1 g2.1).2 h3, (h2 _ _ ⟨_, _, rfl⟩ g2 g1).2 h4⟩⟩
      · rintro (h | ⟨_, _, e, g1, g2, g3, g4, g5⟩ | ⟨_, _, _, h, _⟩)
        · cases h
        · cases e
          refine ⟨g1, g2, g3, (hb_iff hL n g1).2 g4, (lst_iff hL g1 g2 g3).2 (g5.imp id (Or.imp id ?_))⟩
          rintro ⟨z, d, _, _, rfl, rfl, rfl, h⟩
          exact ⟨z, d, rfl, h.imp id fun ⟨h3, h4⟩ => ⟨(h1 _ _ g1 g2.1).1 h3, (h2 _ _ ⟨_, _, rfl⟩ g2 g1).1 h4⟩⟩
        · cases h
    | ps a b c =>
      constructor
      · rintro ⟨g1, g2, g3, g4, g5, g6, g7⟩
        refine Or.inr (Or.inr ⟨a, b, c, rfl, g1, g2, g3, g4, g5, g6, ?_⟩)
        rintro a' b' c' _ rfl rfl
        exact (h1 _ _ g3.1 g1).2 ((opow_lt_opow_iff_right hL.one).1 ((le_step hL.one (g3.2.1.pos hL g3.2.2.2.2.1)).trans_lt g7))
      · rintro (h | ⟨_, _, h, _⟩ | ⟨_, _, _, e, g1, g2, g3, g4, g5, g6, g7⟩)
        · cases h
        · cases h
        · cases e
          refine ⟨g1, g2, g3, g4, g5, g6, ?_⟩
          have lT : T ≤ T ^ val T a := by
            have := opow_le_opow_right hL.limit.pos (Order.one_le_iff_pos.2 (g1.pos hL g4)); rwa [opow_one] at this
          cases c with
          | oo => exact Tpos hL.one _
          | cons p q => exact (g3.ltT hL trivial).trans_le lT
          | ps p q r =>
            obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := id g3
            exact (lt_succ_pow hL.one (k2.ltT hL k6) k7).trans_le (opow_le_opow_right hL.limit.pos (Order.succ_le_of_lt ((h1 _ _ k1 g1).1 (g7 _ _ _ _ rfl rfl))))
          | _ => exact g3.elim
    | _ => exact ⟨fun h => h.elim, fun h => by rcases h with h | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h⟩
  · have di := dc_isO
    dr [dh, di, d1]
  · intro S S' x y z h
    have hx : Sb3 x y z x := s_1
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · refine exists_congr fun a => exists_congr fun b => and_congr_right fun e => ?_
      subst e
      have b1 := sb_cons hx
      rw [h a a a (by simp only [Nt.Tt.sz]; omega) b1.1 b1.1 b1.1, h b b b (by simp only [Nt.Tt.sz]; omega) b1.2 b1.2 b1.2]
    · refine exists_congr fun a => exists_congr fun b => exists_congr fun c => and_congr_right fun e => ?_
      subst e
      have b1 := sb_ps hx
      rw [h a a a (by simp only [Nt.Tt.sz]; omega) b1.1 b1.1 b1.1, h b b b (by simp only [Nt.Tt.sz]; omega) b1.2.1 b1.2.1 b1.2.1, h c c c (by simp only [Nt.Tt.sz]; omega) b1.2.2 b1.2.2 b1.2.2]
theorem dc_rlt (hL : Large T) (n : ℕ) : Dc 2 fun v => rlt T n (v 0) (v 1) := by
  obtain ⟨P, d1, h1, _⟩ := pr_ex hL n
  have dL := dc_Lg hL n
  refine (show Dc 2 fun v => Lg T n (v 0) ∧ Lg T n (v 1) ∧ ∃ o, o = oo ∧ P o (v 0) (v 1) by dr [dL, d1]).cg fun _ v => ?_
  refine and_congr_right fun g1 => and_congr_right fun g2 => ?_
  rw [← h1 _ _ g1 g2]
  exact ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩
end ROCF.Single.Ct
