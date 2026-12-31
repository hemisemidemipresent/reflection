import ReflectionOCF.Single.Upper.Terms

/-!
# Comparison of values, and the step from `t` to a larger value

* `lst_iff`: when `C(a, b)` is a normal form. `lt_cc`: comparison of two values.
* `nb_tree`: the least second argument for `C(μ, x)` has a term whose roots are roots of `x` or in the closure `Ks` of the critical parts of `x`.
* `tri_of`: if `s < u < s⁺ = C(sg α_s, s)`, then `u` has a critical part `≥ s`, or a larger stage, or the same stage and a larger first argument.
* `climb`: for `t < η`, the last exponent of `α_t` is smaller than that of `α_η`, or `η` has a critical part `≥ t`, or there is `τ ≥ t` with `τ < η < τ⁺` whose critical parts are those of `η` or in `Ks t`.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {n : ℕ} {x y a b c d v t : Tt} {θ κ κ' s : Ordinal.{0}}

/-- Critical parts of `v`. -/
def Kn (T : Ordinal.{0}) (v d : Tt) : Prop := Nd T (val T v) v d ∧ val T d < val T v
inductive Ks (T : Ordinal.{0}) : Tt → Tt → Prop
  | b {t d} : Kn T t d → Ks T t d
  | s {t e d} : Kn T t e → Ks T e d → Ks T t d
/-- `x = r + k` for a natural number `k`. -/
def Rt : Tt → Tt → Prop
  | cons a b, r => (a = oo ∧ Rt b r) ∨ (a ≠ oo ∧ r = cons a b)
  | _, _ => False
/-- `a` is the largest coefficient of the first argument of `v`. -/
def St (T : Ordinal.{0}) (v a : Tt) : Prop := ∃ α β, v = cons α β ∧ α ≠ oo ∧ Cf α a ∧ ∀ c, Cf α c → val T c ≤ val T a
/-- The trichotomy for `s < u < s⁺`. -/
def TriV (T : Ordinal.{0}) (u s : Tt) : Prop := (∃ δ, Kn T u δ ∧ val T s ≤ val T δ) ∨
  ∀ a b, St T u a → St T s b → val T b < val T a ∨ (b = a ∧ ∃ αs βs αu βu, s = cons αs βs ∧ u = cons αu βu ∧ val T αs < val T αu)

theorem rt_nd : ∀ {x r}, Rt x r → Nd T θ x r
  | cons a b, r, h => h.elim (fun h => Or.inl ⟨h.1, rt_nd h.2⟩) fun h => Or.inr ⟨h.1, Or.inl h.2⟩
theorem kn_iff (h0 : a ≠ oo) : Kn T (cons a b) d ↔ (Nd T (val T (cons a b)) a d ∨ Nd T (val T (cons a b)) b d) ∧ val T d < val T (cons a b) := by
  constructor
  · rintro ⟨h1 | ⟨_, rfl | ⟨_, h1⟩⟩, h2⟩
    exacts [absurd h1.1 h0, absurd h2 (lt_irrefl _), ⟨h1, h2⟩]
  · exact fun h => ⟨Or.inr ⟨h0, Or.inr ⟨le_rfl, h.1⟩⟩, h.2⟩
theorem kn_sz (hv : Vt T n v) (h : Kn T v d) : d.sz < v.sz := by
  obtain ⟨_, a, b, rfl, h0⟩ := hv
  simp only [Nt.Tt.sz]
  rcases ((kn_iff h0).1 h).1 with h | h <;> (have := nd_sz h; omega)

section
variable (hL : Large T)
include hL
theorem C_limit {α β : Ordinal.{0}} (hα : Ex T α) (h0 : α ≠ 0) (hβ : β < T) : IsLimit (C T α β) := by
  obtain ⟨g1, _, g3⟩ := C_mem hL hα hβ
  exact ((A.iff.1 (Lv.iff.1 g3).1).1 h0).limit ((Ordinal.zero_le _).trans_lt g1)
theorem val_ne (ha : Lg T n a) (h : a ≠ oo) : val T a ≠ 0 := (ha.pos hL h).ne'
/-! ## Normal forms and comparison -/
theorem not_lst {α β β' : Ordinal.{0}} (hα : Ex T α) (hβ : β < T) (h1 : β' < β) (h2 : β < C T α β') : ¬ Lst T α β := fun h => h β' h1 (C_const hL hα hβ h1.le h2)
theorem lst_iff (ha : Lg T n a) (hb : Lg T n b) (hbO : b.isO) :
    Lst T (val T a) (val T b) ↔ b = oo ∨ a = oo ∨ ∃ z d, b = cons z d ∧ (z = a ∨ val T a < val T z ∧ Co T (val T b) (val T a)) := by
  have ea := ha.ex hL
  have bT := hb.ltT hL hbO
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    obtain ⟨b0, a0, h3⟩ := h'
    cases b with
    | oo => exact b0 rfl
    | cons z d =>
      obtain ⟨g1, g2, g3, _, g5⟩ := id hb
      have ez := g1.ex hL; have dT := g2.ltT hL g3
      obtain ⟨h4, h5⟩ := h3 z d rfl
      have hd := lt_arg hL hb
      rcases lt_trichotomy (val T a) (val T z) with h6 | h6 | h6
      · have h7 := h5 h6
        rcases lt_trichotomy (C T (val T a) (val T d)) (val T (cons z d)) with h8 | h8 | h8
        · exact h7 ((C_mem hL ea dT).2.1.mono hL.one h8.le)
        · exact h4 (val_inj hL g1 ha (C_inj hL ez ea dT dT h8.symm))
        · exact not_lst hL ea bT hd h8 h
      · exact h4 (val_inj hL g1 ha h6.symm)
      · obtain ⟨y, hy, h7⟩ : ∃ y < val T (cons z d), Co T y (val T z) := by
          by_cases hz : z = oo
          · subst hz; exact ⟨0, hb.pos hL b0, .zero⟩
          · exact Co.cont hL.one (Vt.limit hL ⟨hb, z, d, rfl, hz⟩) (C_mem hL ez dT).2.1
        have h8 := max_lt hy hd
        have h9 := (C_mem hL ea (h8.trans bT)).1
        refine not_lst hL ea bT h8 ?_ h
        have := C_closed hL ea (h8.trans bT) h6 (h7.mono hL.one ((le_max_left _ _).trans h9.le)) h9
        rwa [← C_const hL ez (h8.trans bT) (le_max_right _ _) h8] at this
    | _ => exact hbO.elim
  · rintro (rfl | rfl | ⟨z, d, rfl, h⟩) β hβ
    · exact absurd hβ (Ordinal.not_lt_zero _)
    · show C T 0 β ≠ C T 0 _
      rw [C_zero, C_zero]; exact fun h => hβ.ne (Order.succ_injective h)
    · refine ne_of_lt (lt_of_le_of_lt ?_ (C_mem hL ea bT).1)
      rcases h with rfl | ⟨h1, h2⟩
      · exact C_le_val hL ea (hb.2.1.ltT hL hb.2.2.1) hβ
      · exact (C_closed hL (hb.1.ex hL) (hb.2.1.ltT hL hb.2.2.1) h1 h2 hβ).le
theorem lt_cc {a' b' : Tt} (h : Lg T n (cons a b)) (h' : Lg T n (cons a' b')) : val T (cons a b) < val T (cons a' b') ↔
    (val T a < val T a' ∧ val T b < val T (cons a' b') ∧ Co T (val T (cons a' b')) (val T a)) ∨ (a = a' ∧ val T b < val T b') ∨
      (val T a' < val T a ∧ ¬ (val T b' < val T (cons a b) ∧ Co T (val T (cons a b)) (val T a'))) := by
  have ea := h.1.ex hL; have ea' := h'.1.ex hL
  have bT := h.2.1.ltT hL h.2.2.1; have bT' := h'.2.1.ltT hL h'.2.2.1
  rcases lt_trichotomy (val T a) (val T a') with h1 | h1 | h1
  · have e := C_lt_iff hL ea' bT' bT h1 ea
    have n1 : a ≠ a' := fun e => by subst e; exact lt_irrefl _ h1
    exact ⟨fun h2 => Or.inl ⟨h1, e.1 h2⟩, fun h2 => by rcases h2 with h2 | h2 | h2; exacts [e.2 h2.2, absurd h2.1 n1, absurd h2.1 h1.not_lt]⟩
  · obtain rfl := val_inj hL h.1 h'.1 h1
    have e := C_lt_same hL ea bT bT' h.2.2.2.2 h'.2.2.2.2
    exact ⟨fun h2 => Or.inr (Or.inl ⟨rfl, e.1 h2⟩), fun h2 => by rcases h2 with h2 | h2 | h2; exacts [absurd h2.1 (lt_irrefl _), e.2 h2.2, absurd h2.1 (lt_irrefl _)]⟩
  · have e := C_lt_iff hL ea bT bT' h1 ea'
    have n1 : a ≠ a' := fun e => by subst e; exact lt_irrefl _ h1
    have n2 : val T (cons a b) ≠ val T (cons a' b') := fun h2 => h1.ne' (C_inj hL ea ea' bT bT' h2)
    constructor
    · exact fun h2 => Or.inr (Or.inr ⟨h1, fun h3 => absurd (e.2 h3) h2.not_lt⟩)
    · rintro (h2 | h2 | h2)
      exacts [absurd h2.1 h1.not_lt, absurd h2.1 n1, (lt_or_gt_of_ne n2).resolve_right fun h3 => h2.2 (e.1 h3)]

/-! ## Roots -/
omit hL in
theorem rt_V : ∀ {x r}, Lg T n x → Rt x r → Vt T n r
  | cons a b, r, h, h1 => h1.elim (fun h1 => rt_V h.2.1 h1.2) fun h1 => ⟨h1.2 ▸ h, a, b, h1.2, h1.1⟩
theorem rt_le : ∀ {x r}, Lg T n x → Rt x r → val T r ≤ val T x
  | cons a b, r, h, h1 => h1.elim (fun h1 => (rt_le h.2.1 h1.2).trans (lt_arg hL h).le) fun h1 => by rw [h1.2]
omit hL in
theorem rt_sz : ∀ {x r}, Rt x r → r.sz ≤ x.sz
  | cons a b, r, h1 => h1.elim (fun h1 => by have := rt_sz h1.2; simp only [Nt.Tt.sz]; omega) fun h1 => by rw [h1.2]
omit hL in
theorem rt_self (h0 : a ≠ oo) {r : Tt} : Rt (cons a b) r ↔ r = cons a b := ⟨fun h => h.elim (fun h => absurd h.1 h0) fun h => h.2, fun h => Or.inr ⟨h0, h⟩⟩
/-- Values `< θ` are not decomposed. -/
theorem nd_low : ∀ {x d}, Lg T n x → x.isO → val T x < θ → Nd T θ x d → Rt x d
  | cons a b, d, h, _, h1, h2 => by
    rcases h2 with ⟨h0, h2⟩ | ⟨h0, h2 | ⟨h3, _⟩⟩
    exacts [Or.inl ⟨h0, nd_low h.2.1 h.2.2.1 ((lt_arg hL h).trans h1) h2⟩, Or.inr ⟨h0, h2⟩, absurd h1 h3.not_lt]
  | ps _ _ _, _, _, h, _, _ => h.elim
theorem lt_nodes {l : Ordinal.{0}} (hl : IsLimit l) : ∀ {x}, Lg T n x → x.isO → val T x < κ → (∀ d, Nd T κ x d → val T d < κ → val T d < l) → val T x < l
  | oo, _, _, _, _ => hl.pos
  | cons a b, h, _, h1, h2 => by
    by_cases h0 : a = oo
    · subst h0
      rw [val_succ hL]
      exact hl.succ_lt (lt_nodes hl h.2.1 h.2.2.1 ((lt_arg hL h).trans h1) fun d hd => h2 d (Or.inl ⟨rfl, hd⟩))
    · exact h2 _ (Or.inr ⟨h0, Or.inl rfl⟩) h1
/-- Roots of the second argument are critical parts. -/
theorem rt_kn (h : Lg T n (cons a b)) (h0 : a ≠ oo) {r : Tt} (hr : Rt b r) : Kn T (cons a b) r :=
  (kn_iff h0).2 ⟨Or.inr (rt_nd hr), (rt_le hL h.2.1 hr).trans_lt (lt_arg hL h)⟩

/-! ## Least second arguments -/
theorem nb_tree : ∀ N : ℕ, ∀ x : Tt, x.sz ≤ N → Lg T n x → x.isO → ∀ μ, Ex T μ → ∃ y, Lg T n y ∧ y.isO ∧ val T y = nb T μ (val T x) ∧ ∀ r, Rt y r → Rt x r ∨ ∃ r0, Rt x r0 ∧ Ks T r0 r := by
  intro N
  induction N with
  | zero => intro x h; have := x.sz_pos; omega
  | succ N ih =>
  intro x hN hx hO μ hμ
  have xT := hx.ltT hL hO
  cases x with
  | oo => exact ⟨oo, trivial, trivial, (Ordinal.le_zero.1 (nb_mem hL hμ xT).2).symm, fun r h => h.elim⟩
  | cons z d =>
    obtain ⟨g1, g2, g3, g4, g5⟩ := id hx
    simp only [Nt.Tt.sz] at hN
    have hd := lt_arg hL hx
    have dT := g2.ltT hL g3
    by_cases h0 : z = oo
    · subst h0
      by_cases hμ0 : μ = 0
      · subst hμ0
        refine ⟨_, hx, trivial, (nb_self hL hμ xT fun β hβ => ?_).symm, fun r h => Or.inl h⟩
        rw [C_zero]; exact Order.succ_le_of_lt hβ
      · obtain ⟨y, h1, h2, h3, h4⟩ := ih d (by omega) g2 g3 μ hμ
        refine ⟨y, h1, h2, h3.trans (nb_eq hL hμ xT hd.le ?_).symm, fun r hr => (h4 r hr).imp (fun h => Or.inl ⟨rfl, h⟩) fun ⟨r0, h, h'⟩ => ⟨r0, Or.inl ⟨rfl, h⟩, h'⟩⟩
        rw [val_succ hL]
        exact (C_limit hL hμ hμ0 dT).succ_lt (C_mem hL hμ dT).1
    have ez := g1.ex hL
    have self : nb T μ (val T (cons z d)) = val T (cons z d) → ∃ y, Lg T n y ∧ y.isO ∧ val T y = nb T μ (val T (cons z d)) ∧ ∀ r, Rt y r → Rt (cons z d) r ∨ ∃ r0, Rt (cons z d) r0 ∧ Ks T r0 r :=
      fun h => ⟨_, hx, trivial, h.symm, fun r h => Or.inl h⟩
    rcases lt_trichotomy (val T (cons z d)) (C T μ (val T d)) with h1 | h1 | h1
    · obtain ⟨y, k1, k2, k3, k4⟩ := ih d (by omega) g2 g3 μ hμ
      refine ⟨y, k1, k2, k3.trans (nb_eq hL hμ xT hd.le h1).symm, fun r hr => Or.inr ⟨_, (rt_self h0).2 rfl, ?_⟩⟩
      rcases k4 r hr with h | ⟨r0, h, h'⟩
      exacts [.b (rt_kn hL hx h0 h), .s (rt_kn hL hx h0 h) h']
    · exact self (nb_self hL hμ xT fun β hβ => by rw [h1] at hβ ⊢; exact C_le_val hL hμ dT hβ)
    · obtain ⟨u1, u2, _⟩ := C_mem hL hμ dT
      rcases lt_trichotomy μ (val T z) with h2 | h2 | h2
      · exact self (nb_self hL hμ xT fun β hβ => (C_closed hL ez dT h2 (u2.mono hL.one h1.le) hβ).le)
      · exact absurd h1 (by rw [h2]; exact lt_irrefl _)
      · have cz := (C_mem hL ez dT).2.1
        obtain ⟨e, he, hpe⟩ : ∃ e, Kn T (cons z d) e ∧ C T μ (val T d) ≤ val T e := by
          by_contra h3
          push_neg at h3
          have h4 := co_in hL (κ' := C T μ (val T d)) xT.le g1 cz fun e he he' => h3 e ((kn_iff h0).2 ⟨Or.inl he, he'⟩)
          exact absurd h1 (C_closed hL hμ dT h2 h4 u1).not_lt
        obtain ⟨m, ⟨m1, m2⟩, m3⟩ := nd_max (T := T) (θ := val T (cons z d)) (val T (cons z d)) (cons z d) ⟨e, he⟩
        have km : Kn T (cons z d) m := ⟨m1, m2⟩
        have hpm := hpe.trans (m3 e he.1 he.2)
        have vm := nd_V hx m1
        have msz := kn_sz ⟨hx, z, d, rfl, h0⟩ km
        simp only [Nt.Tt.sz] at msz
        have mO : m.isO := by obtain ⟨_, _, _, rfl, _⟩ := vm; trivial
        have mT := vm.1.ltT hL mO
        have hq := (C_mem hL hμ mT).1
        have h5 : Co T (C T μ (val T m)) (val T z) := co_in hL xT.le g1 cz fun e he he' => (m3 e ((kn_iff h0).2 ⟨Or.inl he, he'⟩).1 he').trans_lt hq
        have h6 := C_closed hL hμ mT h2 h5 hq
        rw [← C_const hL ez mT (u1.le.trans hpm) m2] at h6
        obtain ⟨y, k1, k2, k3, k4⟩ := ih m (by omega) vm.1 mO μ hμ
        refine ⟨y, k1, k2, k3.trans (nb_eq hL hμ xT m2.le h6).symm, fun r hr => Or.inr ⟨_, (rt_self h0).2 rfl, ?_⟩⟩
        obtain ⟨_, a', b', rfl, h0'⟩ := vm
        rcases k4 r hr with h | ⟨r0, h, h'⟩
        · rw [(rt_self h0').1 h]; exact .b km
        · rw [(rt_self h0').1 h] at h'; exact .s km h'
  | _ => exact hO.elim

/-! ## The trichotomy -/
/-- If `s < v` and all critical parts of `v` are below `s`, then `v` has the larger first argument. -/
theorem fst_lt {as bs av bv : Tt} (hs : Lg T n (cons as bs)) (s0 : as ≠ oo) (hv : Lg T n (cons av bv)) (v0 : av ≠ oo) (hlt : val T (cons as bs) < val T (cons av bv))
    (hK : ∀ d, Kn T (cons av bv) d → val T d < val T (cons as bs)) : val T as < val T av ∧ val T bv < val T (cons as bs) := by
  have vT := hv.ltT hL trivial
  have hb : val T bv < val T (cons as bs) := lt_nodes hL (Vt.limit hL ⟨hs, _, _, rfl, s0⟩) hv.2.1 hv.2.2.1 (lt_arg hL hv) fun d h1 h2 => hK d ((kn_iff v0).2 ⟨Or.inr h1, h2⟩)
  refine ⟨?_, hb⟩
  have ea := hs.1.ex hL; have bT := hs.2.1.ltT hL hs.2.2.1
  rcases lt_trichotomy (val T as) (val T av) with h | h | h
  · exact h
  · refine absurd hlt (not_lt.2 ?_)
    show C T (val T av) (val T bv) ≤ C T (val T as) (val T bs)
    rw [← h]; exact C_le_val hL ea bT hb
  · refine absurd hlt (C_closed hL ea bT h ?_ hb).not_lt
    exact co_in hL vT.le hv.1 (C_mem hL (hv.1.ex hL) (hv.2.1.ltT hL hv.2.2.1)).2.1 fun d h1 h2 => hK d ((kn_iff v0).2 ⟨Or.inl h1, h2⟩)
theorem sg_co (h : Lg T n (cons a b)) (h0 : a ≠ oo) {u : Ordinal.{0}} (hu : IsLimit u) (hle : val T (cons a b) ≤ u) : Co T u (sg T (val T a)) :=
  G.sg hL.one hL.limit (Q_succ hL.one hu) ((C_mem hL (h.1.ex hL) (h.2.1.ltT hL h.2.2.1)).2.1.mono hL.one hle) (val_ne hL h.1 h0)
theorem tri_of {as bs : Tt} {u : Tt} (hs : Lg T n (cons as bs)) (s0 : as ≠ oo) (hu : Vt T n u) (h1 : val T (cons as bs) < val T u)
    (h2 : val T u < C T (sg T (val T as)) (val T (cons as bs))) : TriV T u (cons as bs) := by
  have hul := hu.limit hL
  obtain ⟨hu, au, bu, rfl, u0⟩ := hu
  by_cases hK : ∃ δ, Kn T (cons au bu) δ ∧ val T (cons as bs) ≤ val T δ
  · exact Or.inl hK
  push_neg at hK
  obtain ⟨h3, h4⟩ := fst_lt hL hs s0 hu u0 h1 hK
  have sT := hs.ltT hL trivial
  have cσ := sg_co hL hs s0 hul h1.le
  have eu := hu.1.ex hL; have buT := hu.2.1.ltT hL hu.2.2.1
  have h5 : val T au < sg T (val T as) := by
    by_contra h5
    rcases (not_lt.1 h5).lt_or_eq with h6 | h6
    · exact absurd h2 (C_closed hL eu buT h6 cσ h1).not_lt
    · refine absurd h2 (not_lt.2 (le_of_eq ?_))
      have h1' : val T (cons as bs) < C T (sg T (val T as)) (val T bu) := by rw [h6]; exact h1
      rw [← C_const hL cσ.ex sT h4.le h1', h6]; rfl
  refine Or.inr fun a b ha hb => ?_
  obtain ⟨_, _, e, _, ha1, ha2⟩ := ha
  cases e
  obtain ⟨_, _, e, _, hb1, hb2⟩ := hb
  cases e
  have h6 : G T (Iic (val T a)) (val T as) := G.of_sg hL.one (fun x (hx : x ≤ val T a) y hy _ => show y ≤ val T a from hy.trans hx) (hs.1.ex hL) (val_ne hL hs.1 s0) ((g_cf hL hu.1).2 ha2) h3.le h5
  have h7 : val T b ≤ val T a := (g_cf hL hs.1).1 h6 b hb1
  rcases lt_or_eq_of_le h7 with h7 | h7
  · exact Or.inl h7
  · exact Or.inr ⟨val_inj hL (cf_lg hs.1 hb1).1 (cf_lg hu.1 ha1).1 h7, _, _, _, _, rfl, rfl, h3⟩

/-! ## Terms with given coefficients -/
omit hL in
theorem tree_of {A : Set Tt} (hA : ∀ c ∈ A, Lg T n c ∧ c.isO ∧ c ≠ oo) {α : Ordinal.{0}} (h : G T (val T '' A) α) : ∃ t, Lg T n t ∧ val T t = α ∧ ∀ c, Cf t c → c ∈ A := by
  induction h with
  | zero => exact ⟨oo, trivial, rfl, fun c h => h.elim⟩
  | @step a b c h h1 h2 h3 h' h4 i1 i2 =>
    obtain ⟨b, hb, rfl⟩ := h1
    obtain ⟨a, a1, rfl, a2⟩ := i1
    obtain ⟨c, c1, rfl, c2⟩ := i2
    obtain ⟨b1, b2, b3⟩ := hA b hb
    by_cases ha : a = oo
    · subst ha
      have e0 : val T (oo : Tt) = 0 := rfl
      rw [e0, opow_zero, Ordinal.lt_one_iff_zero] at h4
      refine ⟨b, b1, by rw [h4, e0, opow_zero, one_mul, add_zero], fun c hc => ?_⟩
      rw [(cf_val b2 b3).1 hc]; exact hb
    · exact ⟨ps a b c, ⟨a1, b1, c1, ha, b3, b2, h4⟩, rfl, fun d hd => by rcases hd with hd | rfl | hd; exacts [a2 d hd, hb, c2 d hd]⟩

/-! ## The step from `t` to a larger value -/
theorem climb {t η : Tt} (ht : Vt T n t) (hη : Vt T n η) (hlt : val T t < val T η) :
    (∃ a b a' b', t = cons a b ∧ η = cons a' b' ∧ lx T (val T a) < lx T (val T a')) ∨ (∃ δ, Kn T η δ ∧ val T t ≤ val T δ) ∨
    ∃ τ, Vt T n τ ∧ val T t ≤ val T τ ∧ val T τ < val T η ∧ (∀ u, Vt T n u → val T τ < val T u → val T u ≤ val T η → TriV T u τ) ∧ ∀ d, Kn T τ d → Kn T η d ∨ Ks T t d := by
  have hηl := hη.limit hL
  obtain ⟨ht, at', bt, rfl, t0⟩ := ht
  obtain ⟨hη, aη, bη, rfl, η0⟩ := hη
  by_cases hB : lx T (val T at') < lx T (val T aη)
  · exact Or.inl ⟨_, _, _, _, rfl, rfl, hB⟩
  by_cases hK : ∃ δ, Kn T (cons aη bη) δ ∧ val T (cons at' bt) ≤ val T δ
  · exact Or.inr (Or.inl hK)
  refine Or.inr (Or.inr ?_)
  push_neg at hK
  obtain ⟨h1, h2⟩ := fst_lt hL ht t0 hη η0 hlt hK
  have eη := hη.1.ex hL; have bηT := hη.2.1.ltT hL hη.2.2.1; have ηT := hη.ltT hL trivial
  have tT := ht.ltT hL trivial
  have cη := (C_mem hL eη bηT).2.1
  -- `η < τ⁺`
  have up : ∀ {a b : Tt}, Lg T n (cons a b) → a ≠ oo → val T (cons at' bt) ≤ val T (cons a b) → val T aη < sg T (val T a) →
      ∀ u, Vt T n u → val T (cons a b) < val T u → val T u ≤ val T (cons aη bη) → TriV T u (cons a b) := by
    intro a b h h0 hle hsg u hu h3 h4
    refine tri_of hL h h0 hu h3 (h4.trans_lt ?_)
    have τT := h.ltT hL trivial
    have eσ := (sg_co hL h h0 (Vt.limit hL ⟨h, a, b, rfl, h0⟩) le_rfl).ex
    have hσ := (C_mem hL eσ τT).1
    exact C_closed hL eσ τT hsg (co_in hL ηT.le hη.1 cη fun d h5 h6 => (hK d ((kn_iff η0).2 ⟨Or.inl h5, h6⟩)).trans (hle.trans_lt hσ)) (h2.trans (hle.trans_lt hσ))
  by_cases h3 : val T aη < sg T (val T at')
  · exact ⟨_, ⟨ht, _, _, rfl, t0⟩, le_rfl, hlt, up ht t0 le_rfl h3, fun d hd => Or.inr (.b hd)⟩
  obtain ⟨μ, k1, k2, k3, k4⟩ := trunc hL.one (ht.1.ex hL) (val_ne hL ht.1 t0) eη (not_lt.1 h3) (not_lt.1 hB)
  obtain ⟨m, m1, rfl, m2⟩ := tree_of (A := {c | Cf aη c}) (fun c hc => cf_lg hη.1 hc) (k4 _ ((g_cf hL hη.1).2 fun c hc => ⟨c, hc, rfl⟩))
  have em := m1.ex hL
  have m0 : m ≠ oo := fun e => by subst e; exact absurd k1 (Ordinal.not_lt_zero _)
  obtain ⟨y, y1, y2, y3, y4⟩ := nb_tree hL _ _ le_rfl ht trivial _ em
  obtain ⟨l1, l2⟩ := Lst.nb hL em tT
  rw [← y3] at l1 l2
  have hτ : Lg T n (cons m y) := ⟨m1, y1, y2, k2.trans hη.2.2.2.1, l1⟩
  have hτt : val T (cons at' bt) < val T (cons m y) := by
    show _ < C T (val T m) (val T y); rw [l2]; exact (C_mem hL em tT).1
  have hτη : val T (cons m y) < val T (cons aη bη) := by
    show C T (val T m) (val T y) < _; rw [l2]
    exact C_closed hL eη bηT k2 (k4 _ cη) hlt
  refine ⟨cons m y, ⟨hτ, _, _, rfl, m0⟩, hτt.le, hτη, up hτ m0 hτt.le k3, fun d hd => ?_⟩
  obtain ⟨hd1 | hd1, hd2⟩ := (kn_iff m0).1 hd
  · obtain ⟨c, c1, c2⟩ := (nd_cf m1).1 hd1
    have c3 := m2 c c1
    have c4 : Nd T (val T (cons aη bη)) c d := nd_shift (fun e he he' => (hK e ((kn_iff η0).2 ⟨Or.inl ((nd_cf hη.1).2 ⟨c, c3, he⟩), he'⟩)).trans hτt) c2
    exact Or.inl ((kn_iff η0).2 ⟨Or.inl ((nd_cf hη.1).2 ⟨c, c3, c4⟩), hd2.trans hτη⟩)
  · have hy : val T y ≤ val T (cons at' bt) := by rw [y3]; exact (nb_mem hL em tT).2
    rcases y4 d (nd_low hL y1 y2 (hy.trans_lt hτt) hd1) with h | ⟨r0, h, h'⟩
    · exfalso
      rw [rt_self t0] at h; subst h
      have e := le_antisymm hy (rt_le hL y1 (nd_low hL y1 y2 (hy.trans_lt hτt) hd1))
      rw [e] at l1
      rcases (lst_iff hL m1 ht trivial).1 l1 with h | h | ⟨z, w, h, h' | h'⟩
      · cases h
      · exact m0 h
      · cases h; subst h'; exact lt_irrefl _ k1
      · cases h; exact absurd h'.1 k1.not_lt
    · rw [rt_self t0] at h; subst h; exact Or.inr h'
end
end ROCF.Single.Ct
