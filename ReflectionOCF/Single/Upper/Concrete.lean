import ReflectionOCF.Single.Upper.Exprs
import ReflectionOCF.Single.Upper.FactsForModels

/-!
# The relations of the well-ordering proof on terms, and the facts

`RC T n`: the relations. `fl_RC`: all facts hold.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt)
open ROCF.Sw (leR Fl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable (T : Ordinal.{0}) (n : ℕ)
def rTm (x : Tt) : Prop := Lg T n x ∧ x.isO
def rlt (x y : Tt) : Prop := Lg T n x ∧ Lg T n y ∧ val T x < val T y
def rNd (θ c d : Tt) : Prop := Vt T n θ ∧ rTm T n c ∧ Nd T (val T θ) c d
def rCr (θ c d : Tt) : Prop := rNd T n θ c d ∧ val T d < val T θ
def rSb (θ c d : Tt) : Prop := rNd T n θ c d ∧ val T θ ≤ val T d
def rst (v a : Tt) : Prop := Vt T n v ∧ St T v a
def rHs (θ c : Tt) : Prop := Vt T n θ ∧ rTm T n c ∧ ∀ d, rSb T n θ c d → ∀ a, rst T n d a → rlt T n a c
def rKs (t d : Tt) : Prop := Vt T n t ∧ Ks T t d
def rdg (v α : Tt) : Prop := Vt T n v ∧ ∃ β, v = cons α β
def rdl (v ξ : Tt) : Prop := Vt T n v ∧ ∃ α β, v = cons α β ∧ ξ = lxT α
def rCo (ξ c : Tt) : Prop := Lg T n ξ ∧ Cf ξ c
def rRt (c r : Tt) : Prop := Lg T n c ∧ Rt c r
def rBt (t s : Tt) : Prop := Vt T n t ∧ Vt T n s ∧ val T s < val T t ∧ ∀ u, Vt T n u → val T s < val T u → val T u ≤ val T t → TriV T u s
def rBl (t s : Tt) : Prop := Vt T n t ∧ Vt T n s ∧ val T t < val T s ∧ ∃ ξ' ξ, rdl T n t ξ' ∧ rdl T n s ξ ∧ rlt T n ξ' ξ
def rLx (ξ η : Tt) : Prop := Lg T n ξ ∧ η = lxT ξ
def rBd (k : ℕ) (x : Tt) : Prop := Lg T n x ∧ val T x < twr T k
def jn : ℕ → Tt
  | 0 => oo
  | j + 1 => w (jn j)
def rId (j : ℕ) (k ξ b : Tt) : Prop := k = ps (jn j) ξ b ∧ rTm T n b ∧ rBd T n (n + 1 - j) ξ
def rLv (j : ℕ) (k : Tt) : Prop := ∃ ξ b, rId T n j k ξ b
def rll (i k : Tt) : Prop := ∃ j' ≤ n, ∃ j < j', rLv T n j i ∧ rLv T n j' k
def rKy (ν i : Tt) : Prop := (∃ ζ F e, ν = ps ζ F e ∧ Mem i F) ∧ ∃ j ≤ n, rLv T n j i
def rCf (ν c : Tt) : Prop := ∃ ζ F e, ν = ps ζ F e ∧ Mem c e
def rTg (ν ζ : Tt) : Prop := ∃ F e, ν = ps ζ F e
def cF : ℕ → ℕ → Tt → Tt → Tt → Prop
  | 0, _, _, _, _ => False
  | m + 1, j, i, ζ, b => ζ ≠ oo ∧ (rId T n j i ζ b ∨ (j < n ∧ ∃ η, rLx T n ζ η ∧ cF m (j + 1) i η b))
def rCi (j : ℕ) (i ζ b : Tt) : Prop := cF T n (n + 1 - j) j i ζ b
def lwB (j : ℕ) (ν k : Tt) : Prop := ∃ ξ b ζ, rId T n j k ξ b ∧ rTg ν ζ ∧ rlt T n ζ ξ ∧ (∀ c, rCo T n ζ c → (c = b ∨ rlt T n c b) ∧ rCf ν c) ∧ ∀ i, rKy T n ν i → rll T n i k ∨ rCi T n j i ζ b
def rLw (ν k : Tt) : Prop := ∃ j ≤ n, lwB T n j ν k
def rSn (y e z : Tt) : Prop := Lg T n z ∧ SnI y e z
def rMo (a b e : Tt) : Prop := Lg T n e ∧ MoI a b e
def RC : ROCF.Sw.Rl Tt where
  Ob := Lg T n
  V := Vt T n
  Tm := rTm T n
  lt := rlt T n
  Bt := rBt T n
  Bl := rBl T n
  Ks := rKs T n
  dg := rdg T n
  dl := rdl T n
  Co := rCo T n
  Rt := rRt T n
  st := rst T n
  Sm x y := x.sz < y.sz
  Hs := rHs T n
  Lx := rLx T n
  Ky := rKy T n
  Cf := rCf
  Lw := rLw T n
  ll := rll T n
  Tg := rTg
  Cr := rCr T n
  Sb := rSb T n
  Sn := rSn T n
  Mo := rMo T n
  Bd := rBd T n
  Lv := rLv T n
  Id := rId T n
  Ci := rCi T n
  z0 := oo
end
variable {T : Ordinal.{0}} {n : ℕ} {x y z e a b c d v t : Tt} {θ κ κ' s : Ordinal.{0}}
theorem Vt.O (h : Vt T n v) : v.isO := by obtain ⟨_, a, b, rfl, _⟩ := h; trivial
theorem Vt.tm (h : Vt T n v) : rTm T n v := ⟨h.1, h.O⟩
theorem Vt.kn {θ : Tt} (h : Vt T n θ) (hc : rTm T n c) : rCr T n θ c d ↔ Nd T (val T θ) c d ∧ val T d < val T θ := ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h' => ⟨⟨h, hc, h'.1⟩, h'.2⟩⟩
theorem k_iff : (RC T n).K t d ↔ Vt T n t ∧ Kn T t d := ⟨fun h => ⟨h.1.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.1, h.1.tm, h.2.1⟩, h.2.2⟩⟩
theorem cf_tm (h : Lg T n x) (hc : Cf x c) : rTm T n c := ⟨(cf_lg h hc).1, (cf_lg h hc).2.1⟩
theorem jn_inj : ∀ {i j}, jn i = jn j → i = j
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | i + 1, j + 1, h => by injection h with h; rw [jn_inj h]
theorem id_lv {j j' : ℕ} {k ξ b ξ' b' : Tt} (h : rId T n j k ξ b) (h' : rId T n j' k ξ' b') : j = j' ∧ ξ = ξ' ∧ b = b' := by
  have := h.1.symm.trans h'.1; injection this with h1 h2 h3; exact ⟨jn_inj h1, h2, h3⟩
theorem lv_inj {j j' : ℕ} {k : Tt} (h : rLv T n j k) (h' : rLv T n j' k) : j = j' := by obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, h'⟩ := h'; exact (id_lv h h').1
theorem tg_inj {ν ζ ζ' : Tt} (h : rTg ν ζ) (h' : rTg ν ζ') : ζ = ζ' := by
  obtain ⟨_, _, h⟩ := h; obtain ⟨_, _, h'⟩ := h'; have := h.symm.trans h'; injection this
theorem lt_max {θ : Tt} (h : rTm T n c) (hr : Rt c x) : Nd T (val T θ) c x := rt_nd hr

/-! ## Lists -/
theorem list_ex {S : Set Tt} (h : S.Finite) : ∃ L, ∀ x, Mem x L ↔ x ∈ S := by
  induction S, h using Set.Finite.induction_on with
  | empty => exact ⟨oo, fun x => ⟨fun h => h, fun h => h⟩⟩
  | @insert a S _ _ ih => obtain ⟨L, hL⟩ := ih; exact ⟨cons a L, fun x => or_congr Iff.rfl (hL x)⟩
theorem mem_fin : ∀ L : Tt, {x | Mem x L}.Finite
  | cons p r => (((mem_fin r).insert p)).subset fun x h => h
  | oo => finite_empty.subset fun x h => h
  | kk => finite_empty.subset fun x h => h
  | w _ => finite_empty.subset fun x h => h
  | nx _ => finite_empty.subset fun x h => h
  | ps _ _ _ => finite_empty.subset fun x h => h
theorem cf_fin : ∀ x : Tt, {c | Cf x c}.Finite
  | cons p r => (finite_singleton (cons p r)).subset fun x h => h
  | ps a b c => ((cf_fin a).union ((finite_singleton b).union (cf_fin c))).subset fun x h => h
  | oo => finite_empty.subset fun x h => h
  | kk => finite_empty.subset fun x h => h
  | w _ => finite_empty.subset fun x h => h
  | nx _ => finite_empty.subset fun x h => h
theorem ci_fin (b : Tt) : ∀ m j ζ, {i | cF T n m j i ζ b}.Finite
  | 0, _, _ => finite_empty.subset fun x h => h
  | m + 1, j, ζ => ((finite_singleton (ps (jn j) ζ b)).union (ci_fin b m (j + 1) (lxT ζ))).subset fun i h => by
      obtain ⟨_, h | ⟨_, η, ⟨_, rfl⟩, h⟩⟩ := h
      exacts [Or.inl h.1, Or.inr h]

section
variable (hL : Large T)
include hL
theorem le_iff (hx : Lg T n x) (hy : Lg T n y) : (x = y ∨ rlt T n x y) ↔ val T x ≤ val T y :=
  ⟨fun h => h.elim (fun h => by rw [h]) fun h => h.2.2.le, fun h => (lt_or_eq_of_le h).symm.imp (val_inj hL hx hy) fun h => ⟨hx, hy, h⟩⟩
theorem twr_mono {j k : ℕ} (h : j ≤ k) : twr T j ≤ twr T k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (right_le_opow _ hL.one)
theorem lx_bd {k : ℕ} (h : Lg T n x) (h1 : val T x < twr T (k + 1)) : val T (lxT x) < twr T k := by
  rw [lxT_val hL h]
  by_cases h0 : val T x = 0
  · rw [h0, lx_zero]; exact Ordinal.pos_iff_ne_zero.2 (twr_ne hL k)
  · exact lx_lt hL.one h0 h1
theorem lxT_le (h : Lg T n x) : val T (lxT x) ≤ val T x := by
  by_cases h0 : x = oo
  · subst h0; exact le_rfl
  · exact (lxT_lt hL h h0).le
theorem st_ex (h : Vt T n v) : ∃ a, St T v a := by
  obtain ⟨h, a, b, rfl, h0⟩ := h
  obtain ⟨m, h1, h2⟩ := cf_max hL h.1 h0
  exact ⟨m, a, b, rfl, h0, h1, h2⟩
theorem st_uq (hv : Vt T n v) (h : St T v a) (h' : St T v b) : a = b := by
  obtain ⟨α, β, rfl, _, h1, h2⟩ := h; obtain ⟨α', β', e, _, h1', h2'⟩ := h'; cases e
  exact val_inj hL (cf_lg hv.1.1 h1).1 (cf_lg hv.1.1 h1').1 (le_antisymm (h2' _ h1) (h2 _ h1'))
/-- Facts on the coefficients of the first argument. -/
theorem arg_co (hv : Vt T n (cons a b)) (h0 : a ≠ oo) (hc : Cf a c) : rHs T n (cons a b) c ∧ ∀ d, rCr T n (cons a b) c d → (RC T n).K (cons a b) d := by
  have hl := hv.1
  have vT := (hl.ltT hL trivial).le
  have co := (C_mem hL (hl.1.ex hL) (hl.2.1.ltT hL hl.2.2.1)).2.1
  refine ⟨⟨hv, cf_tm hl.1 hc, ?_⟩, fun d hd => k_iff.2 ⟨hv, (kn_iff h0).2 ⟨Or.inl ((nd_cf hl.1).2 ⟨c, hc, hd.1.2.2⟩), hd.2⟩⟩⟩
  rintro d ⟨⟨_, _, h1⟩, h2⟩ m ⟨hd, z, w, rfl, z0, h3, h4⟩
  exact ⟨(cf_lg hd.1.1 h3).1, (cf_lg hl.1 hc).1, co_st hL vT hl.1 co hc h1 h2 m h3⟩
theorem sb_k {θ : Tt} (h : rSb T n θ c d) (h1 : Kn T d e) : rCr T n θ c e ∨ rSb T n θ c e := by
  obtain ⟨⟨h2, h3, h4⟩, h5⟩ := h
  obtain ⟨hd, z, w, rfl, z0⟩ := nd_V h3.1 h4
  have h6 : Nd T (val T θ) c e := nd_sub h4 h5 ((((kn_iff z0).1 h1).1).imp (nd_anti h5) (nd_anti h5))
  exact (lt_or_ge (val T e) (val T θ)).imp (fun h => ⟨⟨h2, h3, h6⟩, h⟩) fun h => ⟨⟨h2, h3, h6⟩, h⟩
theorem ci_ex {b : Tt} (hb : rTm T n b) : ∀ m j ζ i, m + j = n + 1 → Lg T n ζ → cF T n m j i ζ b →
    ∃ j', j' < n + 1 ∧ j ≤ j' ∧ ∃ ξ', rId T n j' i ξ' b ∧ val T ξ' ≤ val T ζ ∧ ∀ c, Cf ξ' c → Cf ζ c
  | 0, _, _, _, _, _, h => h.elim
  | m + 1, j, ζ, i, e, hζ, h => by
    obtain ⟨h0, h | ⟨hj, η, ⟨_, rfl⟩, h⟩⟩ := h
    · exact ⟨j, by omega, le_rfl, ζ, h, le_rfl, fun c h => h⟩
    · obtain ⟨j', h1, h2, ξ', h3, h4, h5⟩ := ci_ex hb m (j + 1) (lxT ζ) i (by omega) (lxT_lg hζ) h
      exact ⟨j', h1, by omega, ξ', h3, h4.trans (lxT_le hL hζ), fun c hc => lxT_cf (h5 c hc)⟩
end
end ROCF.Single.Ct
