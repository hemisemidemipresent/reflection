import Mathlib.SetTheory.Ordinal.Veblen
import ReflectionOCF.Properties.Powers
import ReflectionOCF.UpperBound.Abstract.System

/-!
# The functions `ψ_π^ν(a)` satisfy the assumptions of the collapsing theorem, for every `N ≥ 3`

`T` is the set of ordinals below `ε_{K+1}` (as a type in the lowest universe); `v : T → Ord` is its embedding. `sys : Upper.Sys T N`.

The ordinal analysis needs hulls closed under `ω^x`. By `h_powA` this holds at all stages `≥ K`, so stages are shifted by `Z = ω^{K+K}`:
the term with argument `a ∈ T` is `ψ_π^ν(Z ♯ a)`, and the hull `H_γ` of the calculus is `H_{Z ♯ γ}`. In place of the Veblen function the calculus uses
`φ(a,b) = ψ_π(ω^{K+a+1} ♯ b)`, `π = max(a,b)⁺`, a collapse at a stage below `Z`.
-/
noncomputable section
open Ordinal Cardinal Set NaturalOps
namespace ROCF.Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-! ## Regular ordinals are `1`-positive -/
theorem _root_.ROCF.Rg.pos1 {π : Ordinal.{0}} (h : Rg π) : Pos 1 π univ := by
  refine posS.2 ⟨h.limit, fun l Y hY => ?_⟩
  have h1 : ∀ i < π, ∀ α < π, ∃ κ ∈ Y i, α < κ ∧ κ < π := fun i hi => by
    have := (hY i hi).2; rw [Nat.le_zero.1 (hY i hi).1] at this; exact pos0.1 this
  choose! g hg1 hg2 hg3 using h1
  have h2 : ∀ x < π, ∃ b < π, x < b ∧ ∀ i < x, ∀ α < x, g i α < b := by
    intro x hx
    have hc := h.card_lt hx
    obtain ⟨b, hb, h3⟩ := h.sup (ι := x.toType × x.toType) (by
      have e : #(x.toType × x.toType) = x.card * x.card := by simp
      rw [e]; exact Cardinal.mul_lt_of_lt ((le_max_right _ _).trans hc.le) ((le_max_left _ _).trans_lt hc) ((le_max_left _ _).trans_lt hc))
      (fun p => g (tp p.1) (tp p.2)) fun p => hg3 _ ((tp_lt _).trans hx) _ ((tp_lt _).trans hx)
    refine ⟨max b (Order.succ x), max_lt hb (h.limit.succ_lt hx), (Order.lt_succ x).trans_le (le_max_right _ _), fun i hi α hα => ?_⟩
    obtain ⟨p, rfl⟩ := tp_surj hi
    obtain ⟨q, rfl⟩ := tp_surj hα
    exact (h3 (p, q)).trans_le (le_max_left _ _)
  choose! b hb1 hb2 hb3 using h2
  have h3 : ∀ n : ℕ, b^[n] 0 < π := fun n => by
    induction n with
    | zero => exact h.limit.pos
    | succ n ih => rw [Function.iterate_succ_apply']; exact hb1 _ ih
  have hsup : ∃ κ < π, ∀ n : ℕ, b^[n] 0 < κ := h.sup ((mk_le_aleph0).trans_lt ((le_max_right _ _).trans_lt (h.card_lt h.limit.pos))) _ h3
  let κ := sInf {κ | ∀ n : ℕ, b^[n] 0 < κ}
  have hκ : ∀ n : ℕ, b^[n] 0 < κ := csInf_mem (s := {κ | ∀ n : ℕ, b^[n] 0 < κ}) ⟨hsup.choose, hsup.choose_spec.2⟩
  have hκ' : κ < π := by obtain ⟨κ', h4, h5⟩ := hsup; exact (csInf_le' (s := {κ | ∀ n : ℕ, b^[n] 0 < κ}) h5).trans_lt h4
  have hc : ∀ x < κ, ∃ n : ℕ, x ≤ b^[n] 0 := fun x hx => by
    by_contra h4; push_neg at h4
    have h5 : κ ≤ x := csInf_le' (s := {κ | ∀ n : ℕ, b^[n] 0 < κ}) h4
    exact absurd h5 (not_le.2 hx)
  have hm : ∀ m n : ℕ, m ≤ n → b^[m] 0 ≤ b^[n] 0 := fun m n hmn => by
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (hb2 _ (h3 _)).le
  refine ⟨κ, trivial, (hκ 0), hκ', fun i hi => ⟨(hY i (hi.trans hκ')).1, ?_⟩⟩
  rw [Nat.le_zero.1 (hY i (hi.trans hκ')).1]
  refine pos0.2 fun α hα => ?_
  obtain ⟨m, hm1⟩ := hc i hi
  obtain ⟨n, hn1⟩ := hc α hα
  have e1 : i < b^[max m n + 1] 0 := (hm1.trans (hm _ _ (le_max_left _ _))).trans_lt (by rw [Function.iterate_succ_apply']; exact hb2 _ (h3 _))
  have e2 : α < b^[max m n + 1] 0 := (hn1.trans (hm _ _ (le_max_right _ _))).trans_lt (by rw [Function.iterate_succ_apply']; exact hb2 _ (h3 _))
  refine ⟨g i α, hg1 _ (hi.trans hκ') _ (hα.trans hκ'), hg2 _ (hi.trans hκ') _ (hα.trans hκ'), ?_⟩
  have := hb3 _ (h3 (max m n + 1)) i e1 α e2
  rw [← Function.iterate_succ_apply' b] at this; exact this.trans (hκ _)

/-! ## The set `T` -/
/-- `N ≥ 3` and an ordinal `K` that is `(N-1)`-positive in the sense of `Definition.Reflection`. -/
structure Big (N : ℕ) where
  K : Ordinal.{0}
  h3 : 3 ≤ N
  hK : Pos (N - 1) K univ
variable {N : ℕ} (B : Big N)
namespace Big
theorem rg : Rg B.K := K_rg B.h3 B.hK
theorem nx {x : Ordinal.{0}} (hx : x < B.K) : nxt x < B.K := nxt_K B.h3 B.hK hx
/-- `ε_{K+1}`. -/
def th : Ordinal.{0} := ε_ (Order.succ B.K)
theorem K_th : B.K < B.th := (Order.lt_succ _).trans_le (right_le_veblen _ _)
theorem th_eq : ω ^ B.th = B.th := by
  unfold th; rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one _
theorem th_np : NP B.th := B.th_eq ▸ np_pow B.th
theorem th_pow {x : Ordinal.{0}} (h : x < B.th) : ω ^ x < B.th := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 h; rwa [B.th_eq] at this
theorem th_one : (1 : Ordinal.{0}) < B.th := B.rg.sc.one_lt.trans B.K_th
/-- The shift of stages. -/
def Z : Ordinal.{0} := ω ^ (B.K ♯ B.K)
theorem K_KK : B.K < B.K ♯ B.K := by have := nadd_lt_nadd_left B.rg.limit.pos B.K; rwa [nadd_zero] at this
theorem K_Z : B.K < B.Z := lt_pow B.K_KK
theorem Z_th : B.Z < B.th := B.th_pow (B.th_np _ B.K_th _ B.K_th)
theorem Z_mem {s : Stg} {X : Set Ordinal.{0}} : B.Z ∈ H N B.K s X := h_pow (h_add h_K h_K) B.K_KK
/-- Shifted ordinals. -/
def sh (x : Ordinal.{0}) : Ordinal.{0} := B.Z ♯ x
theorem sh_lt {x y : Ordinal.{0}} (h : x < y) : B.sh x < B.sh y := nadd_lt_nadd_left h _
theorem sh_le {x y : Ordinal.{0}} (h : x ≤ y) : B.sh x ≤ B.sh y := nadd_le_nadd_left h _
theorem sh_th {x : Ordinal.{0}} (h : x < B.th) : B.sh x < B.th := B.th_np _ B.Z_th _ h
theorem Z_sh (x : Ordinal.{0}) : B.Z ≤ B.sh x := le_self_nadd
theorem sh_mem {s : Stg} {X : Set Ordinal.{0}} (hX : Comp X ⊆ X) {x : Ordinal.{0}} : B.sh x ∈ H N B.K s X ↔ x ∈ H N B.K s X :=
  (H_add_iff B.rg.sc hX).trans ⟨fun h => h.2, fun h => ⟨B.Z_mem, h⟩⟩
theorem sh_big (x : Ordinal.{0}) : st B.K 0 ≤ st (B.sh x) 0 ∧ st 0 0 < st (B.sh x) 0 :=
  ⟨st0_le (B.K_Z.le.trans (B.Z_sh x)), st_lt.2 (Or.inl ((B.rg.limit.pos.trans B.K_Z).trans_le (B.Z_sh x)))⟩
abbrev T : Type := B.th.toType
end Big

/-! ### The function that replaces the Veblen function -/
section
variable {B}
def pa (B : Big N) (a b : Ordinal.{0}) : Ordinal.{0} := ω ^ (B.K ♯ a ♯ 1) ♯ b
def ph (B : Big N) (a b : Ordinal.{0}) : Ordinal.{0} := psi N B.K (nxt (max a b)) nl (pa B a b)
variable {a a' b x y : Ordinal.{0}}
theorem K_exp (a : Ordinal.{0}) : B.K < B.K ♯ a ♯ 1 := by rw [nadd_one]; exact Order.lt_succ_of_le le_self_nadd
theorem pa_Z (ha : a < B.K) (hb : b < B.K) : pa B a b < B.Z := by
  refine np_pow _ _ ((opow_lt_opow_iff_right one_lt_omega0).2 ?_) _ (hb.trans B.K_Z)
  rw [nadd_assoc]; exact nadd_lt_nadd_left (B.rg.nadd ha B.rg.sc.one_lt) _
theorem pa_pos : st 0 0 < st (pa B a b) 0 := st_lt.2 (Or.inl ((opow_pos _ omega0_pos).trans_le le_self_nadd))
theorem pa_mem {s : Stg} {X : Set Ordinal.{0}} (hX : Comp X ⊆ X) (hs : st 0 0 < s) (ha : a ∈ H N B.K s X) (hb : b ∈ H N B.K s X) : pa B a b ∈ H N B.K s X :=
  h_add (h_pow (h_add (h_add h_K ha) (h_one B.rg (fun _ => B.nx) hX hs)) (K_exp a)) hb
theorem pa_inv {s : Stg} {η : Ordinal.{0}} (h : pa B a b ∈ H N B.K s (Iio η)) : a ∈ H N B.K s (Iio η) ∧ b ∈ H N B.K s (Iio η) := by
  obtain ⟨h1, h2⟩ := (H_add_iff B.rg.sc (comp_Iio η)).1 h
  have h3 := H_pow B.rg (fun _ => B.nx) (K_exp a) h1
  exact ⟨((H_add_iff B.rg.sc (comp_Iio η)).1 ((H_add_iff B.rg.sc (comp_Iio η)).1 h3).1).2, h2⟩
theorem ph_rg (ha : a < B.K) (hb : b < B.K) : RegK B.K (nxt (max a b)) := ⟨rg_nxt _, (B.nx (max_lt ha hb)).le⟩
theorem ph_lt (ha : a < B.K) (hb : b < B.K) : ph B a b < nxt (max a b) := by
  have h0 : ∀ {z}, z ≤ max a b → z ∈ H N B.K (st (pa B a b) 0) (Iio (nxt (max a b))) := fun h => H_sub _ _ (h.trans_lt (lt_nxt _))
  refine psi_lt ((rg_nxt _).pos1.mono fun κ _ _ i _ _ => Mh.nil) (h_nxt (h0 le_rfl) (max_lt ha hb))
    (pa_mem (comp_Iio _) pa_pos (h0 (le_max_left _ _)) (h0 (le_max_right _ _))) fun c ⟨_, _, _, h⟩ => absurd h id
theorem ph_in {s : Stg} {X : Set Ordinal.{0}} (hX : Comp X ⊆ X) (hs : st (pa B a b) 0 < s) (ha : a < B.K) (hb : b < B.K) (h1 : a ∈ H N B.K s X) (h2 : b ∈ H N B.K s X) :
    ph B a b ∈ H N B.K s X := by
  refine h_psi (h_nxt ?_ (max_lt ha hb)) (pa_mem hX (pa_pos.trans hs) h1 h2) (ph_rg ha hb) (fun c ⟨_, _, _, h⟩ => absurd h id) adm_nil (by rw [code_nl]; exact hs)
  rcases max_choice a b with h | h <;> rw [h] <;> assumption
theorem ph_cand (ha : a < B.K) (hb : b < B.K) : (∀ x ∈ H N B.K (st (pa B a b) 0) (Iio (ph B a b)), x < nxt (max a b) → x < ph B a b) ∧ a < ph B a b ∧ b < ph B a b := by
  have c := psi_cand (ph_lt ha hb)
  have h := c.cl
  rw [code_nl] at h
  obtain ⟨h1, h2⟩ := pa_inv c.arg
  exact ⟨h, h _ h1 ((le_max_left _ _).trans_lt (lt_nxt _)), h _ h2 ((le_max_right _ _).trans_lt (lt_nxt _))⟩
theorem ph_reg {π : Ordinal.{0}} (hπ : RegK B.K π) (ha : a < π) (hb : b < π) : ph B a b < π :=
  (ph_lt (ha.trans_le hπ.2) (hb.trans_le hπ.2)).trans_le (nxt_le hπ.1 (max_lt ha hb))
theorem ph_ph (ha : a < B.K) (hb : b < B.K) (h1 : a' < ph B a b) (h2 : x < ph B a b) (h : pa B a' x < pa B a b) : ph B a' x < ph B a b := by
  have hl := ph_lt ha hb
  have hK := (B.nx (max_lt ha hb))
  exact (ph_cand ha hb).1 _ (ph_in (comp_Iio _) (st_lt.2 (Or.inl h)) (h1.trans (hl.trans hK)) (h2.trans (hl.trans hK)) (H_sub _ _ h1) (H_sub _ _ h2))
    (ph_reg (ph_rg ha hb) (h1.trans hl) (h2.trans hl))
theorem pa_lt1 (h : x < b) : pa B a x < pa B a b := nadd_lt_nadd_left h _
theorem pa_lt2 (h : a' < a) (hx : x < B.K) : pa B a' x < pa B a b := by
  refine lt_of_lt_of_le ?_ le_self_nadd
  exact np_pow _ _ ((opow_lt_opow_iff_right one_lt_omega0).2 (nadd_lt_nadd_right (nadd_lt_nadd_left h _) _)) _ (hx.trans ((K_exp a).trans_le (right_le_opow _ one_lt_omega0)))
end
section
variable {B}
/-- The embedding of `T` in the ordinals. -/
def v (x : B.T) : Ordinal.{0} := tp x
theorem v_th (x : B.T) : v x < B.th := tp_lt x
theorem v_lt {x y : B.T} : v x < v y ↔ x < y := by unfold v tp; exact Ordinal.typein_lt_typein (α := B.th.toType) (· < ·)
theorem v_le {x y : B.T} : v x ≤ v y ↔ x ≤ y := by rw [← not_lt, ← not_lt, v_lt]
theorem v_inj {x y : B.T} (h : v x = v y) : x = y := le_antisymm (v_le.1 h.le) (v_le.1 h.ge)
theorem v_mono : StrictMono (v (B := B)) := fun _ _ h => v_lt.2 h
open Classical in
/-- The inverse of `v`, on ordinals `< ε_{K+1}`. -/
def u (x : Ordinal.{0}) : B.T := if h : x < B.th then (tp_surj h).choose else (tp_surj ((Ordinal.zero_le _).trans_lt B.K_th)).choose
theorem v_u {x : Ordinal.{0}} (h : x < B.th) : v (u (B := B) x) = x := by unfold u; rw [dif_pos h]; exact (tp_surj h).choose_spec
theorem u_v (x : B.T) : u (v x) = x := v_inj (v_u (v_th x))
theorem v_ex {x : Ordinal.{0}} (h : x < B.th) : ∃ y : B.T, v y = x := ⟨_, v_u h⟩
theorem v_Iio (x : B.T) : v '' Iio x = Iio (v x) := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact v_lt.2 hz
  · intro hy; obtain ⟨z, rfl⟩ := v_ex ((show y < v x from hy).trans (v_th x)); exact ⟨z, v_lt.1 hy, rfl⟩
end

/-! ### Operations -/
def tK : B.T := u B.K
def t0 : B.T := u 0
def t1 : B.T := u 1
def tns (a b : B.T) : B.T := u (v a ♯ v b)
def tpw (a : B.T) : B.T := u (ω ^ v a)
def tup (a b : B.T) : B.T := u (v a + ω ^ v b)
def tph (a b : B.T) : B.T := u (ph B (v a) (v b))
def tcrd (a : B.T) : B.T := u (crd (v a))
open Classical in
def tnx (a : B.T) : B.T := if v a < B.K then u (nxt (v a)) else tK B
section
variable {B}
theorem v_K : v (tK B) = B.K := v_u B.K_th
theorem v_0 : v (t0 B) = 0 := v_u ((Ordinal.zero_le _).trans_lt B.K_th)
theorem v_1 : v (t1 B) = 1 := v_u B.th_one
theorem v_ns (a b : B.T) : v (tns B a b) = v a ♯ v b := v_u (B.th_np _ (v_th a) _ (v_th b))
theorem v_pw (a : B.T) : v (tpw B a) = ω ^ v a := v_u (B.th_pow (v_th a))
theorem v_up (a b : B.T) : v (tup B a b) = v a + ω ^ v b := v_u ((add_le_nadd _ _).trans_lt (B.th_np _ (v_th a) _ (B.th_pow (v_th b))))
theorem v_ph {a b : B.T} (ha : v a < B.K) (hb : v b < B.K) : v (tph B a b) = ph B (v a) (v b) := v_u ((ph_reg ⟨B.rg, le_rfl⟩ ha hb).trans B.K_th)
theorem v_crd (a : B.T) : v (tcrd B a) = crd (v a) := v_u ((crd_le _).trans_lt (v_th a))
theorem v_nx {a : B.T} (h : v a < B.K) : v (tnx B a) = nxt (v a) := by unfold tnx; rw [if_pos h]; exact v_u ((B.nx h).trans B.K_th)
theorem v_nx' {a : B.T} (h : ¬ v a < B.K) : v (tnx B a) = B.K := by unfold tnx; rw [if_neg h]; exact v_K
end

/-! ### Hulls of subsets of `T` -/
/-- `H_γ` as an operator on `T`. -/
def Hop (γ : B.T) : Upper.Op B.T where
  cl X := {x | v x ∈ H N B.K (st (B.sh (v γ)) 0) (CM (v '' X))}
  sub X := fun x hx => sub_cm B.rg (fun _ => B.nx) _ _ ⟨x, hx, rfl⟩
  hull {X Y} h := fun x hx => H_hull le_rfl (cm_hull B.rg (fun _ => B.nx) (B.sh_big _).2 (by rintro _ ⟨y, hy, rfl⟩; exact h hy)) hx
  bd := γ
section
variable {B}
theorem mem_Hop {γ x : B.T} {X : Set B.T} : x ∈ (Hop B γ).cl X ↔ v x ∈ H N B.K (st (B.sh (v γ)) 0) (CM (v '' X)) := Iff.rfl
theorem mem_Hop' {γ x y : B.T} : x ∈ (Hop B γ).cl (Iio y) ↔ v x ∈ Hc N B.K (B.sh (v γ)) (Iio (v y)) := by
  rw [mem_Hop, v_Iio, H_cm_Iio B.rg fun _ => B.nx]; rfl
end
theorem mem_Hs {B : Big N} {γ x y : B.T} : x ∈ (Hop B γ).cl (Iio y) ↔ B.sh (v x) ∈ Hc N B.K (B.sh (v γ)) (Iio (v y)) :=
  mem_Hop'.trans (B.sh_mem (comp_Iio _)).symm
theorem hop_empty {B : Big N} {g x : B.T} (h : x ∈ (Hop B g).cl ∅) : v x ∈ H N B.K (st B.th 0) ∅ := by
  rw [mem_Hop, image_empty, cm_empty] at h
  exact H_mono (st0_le (B.sh_th (v_th g)).le) subset_rfl h
def tarith : Upper.Arith B.T where
  add := tns B
  ex := tpw B
  phi := tph B
  up := tup B
  κ := tK B
  good H := ∃ (s : Stg) (Θ : Set B.T), st B.Z 0 ≤ s ∧ ∀ X, H.cl X = {x | v x ∈ Own.H N B.K s (CM (v '' (Θ ∪ X)))}
  good_ext := by
    rintro H Θ ⟨s, Θ', hs, h⟩
    exact ⟨s, Θ' ∪ Θ, hs, fun X => by show H.cl (Θ ∪ X) = _; rw [h, union_assoc]⟩
  add_mem := by
    rintro H a b ⟨s, Θ, hs, h⟩ h1 h2
    rw [Upper.Op.base, h] at *
    rw [mem_setOf_eq, v_ns]; exact h_add h1 h2
  ex_mem := by
    rintro H a ⟨s, Θ, hs, h⟩ h1
    rw [Upper.Op.base, h] at *
    rw [mem_setOf_eq, v_pw]; exact h_powA B.rg (fun _ => B.nx) (cm_comp _) ((st0_le B.K_Z.le).trans hs) h1
  phi_mem := by
    rintro H a b ⟨s, Θ, hs, h⟩ ha hb h1 h2
    rw [Upper.Op.base, h] at *
    rw [← v_lt, v_K] at ha hb
    rw [mem_setOf_eq, v_ph ha hb]; exact ph_in (cm_comp _) ((st_lt.2 (Or.inl (pa_Z ha hb))).trans_le hs) ha hb h1 h2
  add_lt h := by rw [← v_lt, v_ns, v_ns]; exact nadd_lt_nadd_left (v_lt.2 h) _
  le_add_left a b := by rw [← v_le, v_ns]; exact le_self_nadd
  le_add_right a b := by rw [← v_le, v_ns]; exact le_nadd_self
  le_ex a := by rw [← v_le, v_pw]; exact right_le_opow _ one_lt_omega0
  ex_lt h := by rw [← v_lt, v_pw, v_pw]; exact (opow_lt_opow_iff_right one_lt_omega0).2 (v_lt.2 h)
  ex_two h := by
    have h1 := (opow_lt_opow_iff_right one_lt_omega0).2 (v_lt.2 h)
    rw [← v_lt, v_ns, v_pw, v_pw]; exact np_pow _ _ h1 _ h1
  phi_lt {a b b'} ha hb h := by
    rw [← v_lt, v_K] at ha hb
    rw [← v_lt, v_ph ha hb, v_ph ha ((v_lt.2 h).trans hb)]
    have c := ph_cand ha hb
    exact ph_ph ha hb c.2.1 ((v_lt.2 h).trans c.2.2) (pa_lt1 (v_lt.2 h))
  le_phi ha hb := by
    rw [← v_lt, v_K] at ha hb
    rw [← v_le, v_ph ha hb]; exact (ph_cand ha hb).2.2.le
  phi_dom ha hb := by
    rw [← v_lt, v_K] at ha hb
    rw [← v_lt, v_ph ha hb, v_K]; exact ph_reg ⟨B.rg, le_rfl⟩ ha hb
  phi_add ha hb h1 h2 := by
    rw [← v_lt, v_K] at ha hb
    rw [← v_lt, v_ph ha hb] at h1 h2 ⊢
    rw [v_ns]
    exact (psi_np (ph_rg ha hb)).2 _ h1 _ h2
  phi_phi {a a' b x} ha hb h h1 := by
    rw [← v_lt, v_K] at ha hb
    have h2 := ph_reg ⟨B.rg, le_rfl⟩ ha hb
    rw [← v_lt] at h h1 ⊢; rw [v_ph ha hb] at h1 ⊢; rw [v_ph (h.trans ha) (h1.trans h2)]
    exact ph_ph ha hb (h.trans (ph_cand ha hb).2.1) h1 (pa_lt2 h (h1.trans h2))
  le_up c a := by rw [← v_le, v_up]; exact le_add_right _ _
  up_cases := by
    intro c a r h
    rw [← v_lt, v_up] at h
    rcases up_cases h with h1 | ⟨e, h1, n, h2, h3⟩
    · exact Or.inl (v_le.1 h1)
    right
    obtain ⟨a', rfl⟩ := v_ex (h1.trans (v_th a))
    have it : ∀ n : ℕ, v ((fun x => tup B x a')^[n] c) = v c + ω ^ v a' * n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', v_up, ih, add_assoc]; push_cast; rw [mul_add, mul_one]
    refine ⟨a', v_lt.1 h1, n, ?_, ?_, ?_⟩
    · rw [← v_le, it]; exact h2
    · rw [← v_le, it, v_up]
      refine (add_le_add_iff_left _).2 ?_
      refine ((mul_lt_mul_iff_left (opow_pos _ omega0_pos)).2 (nat_lt_omega0 n)).le.trans ?_
      rw [← opow_succ]; exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt h1)
    · rintro H ⟨s, Θ, hs, h⟩ h5
      rw [Upper.Op.base, h] at *
      exact H_exp B.rg (fun _ => B.nx) (((B.sh_big 0).2.trans_le (by rw [Big.sh, nadd_zero])).trans_le hs) (H_comp B.rg.sc (cm_comp _) h5 _ h3) _ rfl

/-! ## Collapses and degrees on `T` -/
abbrev DT : Type := Dg B.T
/-- The sequence in the ordinals. -/
def vs (ν : ℕ → DT B) : ℕ → Deg := fun i => (ν i).map fun x => B.sh (v x)
def tpsi (π : B.T) (ν : ℕ → DT B) (a : B.T) : B.T := u (psi N B.K (v π) (vs B ν) (B.sh (v a)))
def Ok (π : B.T) (ν : ℕ → DT B) (a : B.T) : Prop := RegK B.K (v π) ∧ AdmK N B.K (v π) (vs B ν) (B.sh (v a)) ∧ psi N B.K (v π) (vs B ν) (B.sh (v a)) < v π
def IsM (κ : B.T) (p : B.T × (ℕ → DT B) × B.T) : Prop := Ok B p.1 p.2.1 p.2.2 ∧ κ = tpsi B p.1 p.2.1 p.2.2
open Classical in
/-- `m_i(κ) = ν_i` for `κ = ψ_π^ν(a)`. -/
def tm (κ : B.T) (i : ℕ) : DT B := if h : (∃ p, IsM B κ p) ∧ 2 ≤ i ∧ i < N then h.1.choose.2.1 i else .nil
def Mah (κ : B.T) : Prop := κ = tK B ∨ ∃ p, IsM B κ p ∧ ∃ i, 2 ≤ i ∧ i < N ∧ p.2.1 i ≠ .nil
section
variable {B}
variable {π κ a : B.T} {ν : ℕ → DT B} {k i : ℕ}
theorem sv_mono : StrictMono fun x : B.T => B.sh (v x) := fun _ _ h => B.sh_lt (v_lt.2 h)
theorem v_psi (h : Ok B π ν a) : v (tpsi B π ν a) = psi N B.K (v π) (vs B ν) (B.sh (v a)) := v_u (h.2.2.trans (v_th π))
theorem m_eq (h : Ok B π ν a) (h2 : 2 ≤ i) (hN : i < N) : tm B (tpsi B π ν a) i = ν i := by
  have h1 : (∃ p, IsM B (tpsi B π ν a) p) ∧ 2 ≤ i ∧ i < N := ⟨⟨(π, ν, a), h, rfl⟩, h2, hN⟩
  unfold tm; rw [dif_pos h1]
  obtain ⟨g1, g2⟩ := h1.1.choose_spec
  generalize h1.1.choose = p at g1 g2 ⊢
  have e := congrArg v g2
  rw [v_psi h, v_psi g1] at e
  exact (Dg.map_inj (sv_mono (B := B)).injective ((psi_inj h.1 g1.1 h.2.1 g1.2.1 h.2.2 g1.2.2 e).2.2 i h2 hN)).symm
theorem m_nil (h : ¬ ((∃ p, IsM B κ p) ∧ 2 ≤ i ∧ i < N)) : tm B κ i = .nil := by unfold tm; rw [dif_neg h]
theorem m_K' (i : ℕ) : tm B (tK B) i = .nil := by
  refine m_nil ?_
  rintro ⟨⟨p, h, h1⟩, _⟩
  have h2 := h.2.2; rw [← v_psi h, ← h1, v_K] at h2
  exact absurd h2 (not_lt.2 h.1.2)
theorem m_out' (h : N ≤ i) : tm B κ i = .nil := m_nil fun h1 => by omega
/-- The degrees of `κ` are really those of `κ`. -/
theorem m_spec (h2 : 2 ≤ i) (hN : i < N) : Mh N (Hc N B.K) (v κ) i ((tm B κ i).map fun x => B.sh (v x)) ∧ Coh (Hc N B.K) (Iio (v κ)) ((tm B κ i).map fun x => B.sh (v x)) := by
  by_cases h : ∃ p, IsM B κ p
  · obtain ⟨⟨π, ν, a⟩, h, rfl⟩ := h
    rw [m_eq h h2 hN, v_psi h]
    exact ⟨(psi_cand h.2.2).mh i h2 hN, (psi_cand h.2.2).coh i h2 hN⟩
  · rw [m_nil fun h1 => h h1.1]; exact ⟨Mh.nil, fun c hc => absurd hc id⟩
theorem mah_reg' (h : Mah B κ) : RegK B.K (v κ) := by
  rcases h with rfl | ⟨⟨π, ν, a⟩, ⟨h, rfl⟩, i, h2, hN, h3⟩
  · rw [v_K]; exact ⟨B.rg, le_rfl⟩
  · rw [v_psi h]
    refine ⟨?_, h.2.2.le.trans h.1.2⟩
    have h4 := (Mh.iff.1 ((psi_cand h.2.2).mh i h2 hN)).1 (by
      intro h5; apply h3; change (ν i).map (fun x => B.sh (v x)) = .nil at h5
      show ν i = .nil
      cases h6 : ν i with | nil => rfl | sn _ _ _ => rw [h6] at h5; cases h5)
    obtain ⟨n, hn⟩ : ∃ n, i - 1 = n + 1 := ⟨i - 2, by omega⟩
    rw [hn] at h4; exact h4.rg
theorem map_ne {x : DT B} (h : x ≠ .nil) : x.map (fun x : B.T => B.sh (v x)) ≠ .nil := by cases x with | nil => exact absurd rfl h | sn _ _ _ => intro h; cases h
theorem mem_cfv {c : Ordinal.{0}} : c ∈ cfs N (vs B ν) ↔ ∃ i, 2 ≤ i ∧ i < N ∧ ∃ d ∈ (ν i).cf, B.sh (v d) = c := by
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ => ?_
  show c ∈ ((ν i).map fun x => B.sh (v x)).cf ↔ _
  rw [Dg.cf_map]; rfl
/-- Forming `ψ_π^ν(a)`. -/
theorem ok_of (hπ : RegK B.K (v π)) (h : Pos 1 (v π) (Mhs N B.K 2 (vs B ν))) (h1 : π ∈ (Hop B a).cl (Iio π)) (h2 : a ∈ (Hop B a).cl (Iio π))
    (h3 : ∀ i, 2 ≤ i → i < N → ∀ d ∈ (ν i).cf, d ≤ a ∧ d ∈ (Hop B a).cl (Iio π) ∧ d ∈ (Hop B d).cl (Iio π))
    (hA : (∀ i, 2 ≤ i → i < N → ∀ c ∈ (vs B ν i).cf, Zz B.K ≤ c ∧ c ≤ B.sh (v a)) → AdmK N B.K (v π) (vs B ν) (B.sh (v a))) : Ok B π ν a := by
  refine ⟨hπ, hA fun i hi hi' c hc => ?_, psi_lt h (mem_Hop'.1 h1) (mem_Hs.1 h2) fun c hc => ?_⟩
  · rw [show vs B ν i = (ν i).map fun x => B.sh (v x) from rfl, Dg.cf_map] at hc
    obtain ⟨d, hd, rfl⟩ := hc; exact ⟨B.Z_sh _, B.sh_le (v_le.2 (h3 i hi hi' d hd).1)⟩
  · obtain ⟨i, hi, hi', d, hd, rfl⟩ := mem_cfv.1 hc
    exact ⟨mem_Hs.1 (h3 i hi hi' d hd).2.1, mem_Hs.1 (h3 i hi hi' d hd).2.2⟩
end
/-- The representation of a collapse as an index of a further collapse. -/
theorem adm_step {B : Big N} {π a : B.T} {ν : ℕ → DT B} (hπ : Mah B π) (hK : π ≠ tK B) (h1 : π ∈ (Hop B a).cl (Iio π))
    (hR : Rul N (vs B (tm B π)) (vs B ν) (B.sh (v a))) (hc : ∀ i, 2 ≤ i → i < N → ∀ c ∈ (vs B ν i).cf, Zz B.K ≤ c ∧ c ≤ B.sh (v a)) : AdmK N B.K (v π) (vs B ν) (B.sh (v a)) := by
  obtain ⟨⟨σ, μ, b⟩, ⟨h, h2⟩, _⟩ := hπ.resolve_left hK
  have e : v π = psi N B.K (v σ) (vs B μ) (B.sh (v b)) := by rw [h2]; exact v_psi h
  have h3 := mem_Hop'.1 h1
  unfold Hc at h3
  rw [e] at h3
  rcases psi_inv B.rg.sc h.1 h.2.1 h.2.2 h3 with h5 | ⟨_, _, _, h6⟩
  · exact absurd h5 (by rw [← e]; exact lt_irrefl (v π))
  have hb : B.sh (v b) < B.sh (v a) := by
    rcases st_lt.1 h6 with h7 | ⟨_, h7⟩
    exacts [h7, absurd h7 (Ordinal.not_lt_zero _)]
  have hμ : ∀ i, 2 ≤ i → i < N → tm B π i = μ i := fun i hi hi' => by rw [h2]; exact m_eq h hi hi'
  refine .step hc hb h.1 h.2.1 e.symm (e ▸ h.2.2) ?_
  rcases hR with ⟨k, g1, g2, g3, g4, g5⟩ | ⟨g1, g2⟩
  · have e' : ∀ i, 2 ≤ i → i < N → vs B (tm B π) i = vs B μ i := fun i hi hi' => by unfold vs; rw [hμ i hi hi']
    refine Or.inl ⟨k, g1, g2, by rwa [e' _ (by omega) g2] at g3, fun i hi hi' => (e' i (by omega) hi').symm.trans (g4 i hi hi'), fun i hi hi' => (g5 i hi hi').trans ?_⟩
    rw [e' k g1 (by omega), e' (k + 1) (by omega) g2]
    split_ifs with h8
    exacts [e' i hi hi', rfl, rfl]
  · refine Or.inr ⟨g1, ?_⟩
    have : vs B (tm B π) 2 = vs B μ 2 := by unfold vs; rw [hμ 2 le_rfl g1]
    rwa [this] at g2
/-- Several degrees are reflected together. -/
theorem refl_all {K π : Ordinal.{0}} {n : ℕ} {ξ : ℕ → Deg} : ∀ k, k ≤ n + 1 → k < N → (∀ i, 2 ≤ i → i ≤ k → Mh N (Hc N K) π i (ξ i)) → Pos (n + 1) π univ →
    Pos (n + 1) π {κ | ∀ i, 2 ≤ i → i ≤ k → Mh N (Hc N K) κ i (ξ i)}
  | 0, _, _, _, h => h.mono fun κ _ _ i h1 h2 => by omega
  | k + 1, h1, h2, h3, h => by
    have ih := refl_all k (by omega) (by omega) (fun i h4 h5 => h3 i h4 (by omega)) h
    by_cases hk : 2 ≤ k + 1
    · refine ((h3 (k + 1) hk le_rfl).refl h2 (by omega) ih).mono ?_
      rintro κ ⟨h4, h5⟩ _ i h6 h7
      rcases h7.lt_or_eq with h8 | rfl
      exacts [h4 i h6 (by omega), h5]
    · exact h.mono fun κ _ _ i h4 h5 => by omega
theorem ok_low' {π a : B.T} {k : ℕ} (hπ : Mah B π) (hk : 2 ≤ k) (ht : Upper.IsTop N (tK B) .nil (tm B) π k) (h1 : π ∈ (Hop B a).cl (Iio π)) (h2 : a ∈ (Hop B a).cl (Iio π))
    (h3 : ∀ i, (tm B π i).cf ⊆ (Hop B a).cl (Iio π) ∧ ∀ c ∈ (tm B π i).cf, c ≤ a) :
    Ok B π (fun i => if i < k then tm B π i else if i = k then .sn (tm B π k) (tm B π (k + 1)) a else .nil) a := by
  have hkN : k < N := by rcases ht with ⟨_, h⟩ | ⟨_, h, _⟩ <;> omega
  have hP : Pos k (v π) univ := by
    rcases ht with ⟨rfl, h⟩ | ⟨_, h, h', _⟩
    · rw [v_K]; obtain rfl : k = N - 1 := by omega
      exact B.hK
    · exact (Mh.iff.1 (m_spec (B := B) (κ := π) (by omega) h).1).1 (map_ne h')
  have hs : Mh N (Hc N B.K) (v π) k (.sn ((tm B π k).map fun x => B.sh (v x)) ((tm B π (k + 1)).map fun x => B.sh (v x)) (B.sh (v a))) :=
    Mh.sn (by omega) hkN hP (m_spec hk hkN).1 (fun h => (m_spec (by omega) h).1) (fun h => by rw [m_out' h]; rfl) _
  refine ok_of (mah_reg' hπ) ?_ h1 h2 ?_ ?_
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h4 := refl_all (N := N) (K := B.K) (ξ := vs B (fun i => if i < n + 1 then tm B π i else if i = n + 1 then .sn (tm B π (n + 1)) (tm B π (n + 1 + 1)) a else .nil))
      (n + 1) le_rfl hkN (fun i h4 h5 => by
        rcases h5.lt_or_eq with h6 | rfl
        · simp only [vs, if_pos h6]; exact (m_spec h4 (by omega)).1
        · simp only [vs, lt_irrefl, if_false, if_true]; exact hs) hP
    refine (h4.le (by omega)).mono fun κ h5 _ i h6 h7 => ?_
    rcases Nat.lt_or_ge (n + 1) i with h8 | h8
    · simp only [vs, if_neg (show ¬ i < n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]; exact Mh.nil
    · exact h5 i h6 h8
  · have c1 : ∀ i, 2 ≤ i → ∀ d ∈ (tm B π i).cf, d ≤ a ∧ d ∈ (Hop B a).cl (Iio π) ∧ d ∈ (Hop B d).cl (Iio π) := fun i hi d hd => by
      have hi' : i < N := by by_contra h; rw [m_out' (not_lt.1 h)] at hd; exact hd
      exact ⟨(h3 i).2 d hd, (h3 i).1 hd, mem_Hs.2 ((m_spec (κ := π) hi hi').2 _ (by rw [Dg.cf_map]; exact ⟨d, hd, rfl⟩))⟩
    intro i hi hi' d hd
    split_ifs at hd with h4 h5
    · exact c1 i hi d hd
    · rcases hd with (hd | hd) | rfl
      · exact c1 k hk d hd
      · exact c1 (k + 1) (by omega) d hd
      · exact ⟨le_rfl, h2, h2⟩
    · exact absurd hd id
  · intro hc
    by_cases hπK : π = tK B
    · subst hπK
      have hk : k + 1 = N := by rcases ht with ⟨_, h⟩ | ⟨h, _⟩; exacts [h, absurd h (lt_irrefl _)]
      rw [v_K]
      refine .top hc fun i hi hi' => ?_
      unfold vs; beta_reduce
      by_cases h4 : i < k
      · rw [if_pos h4, if_neg (by omega), m_K']; rfl
      · obtain rfl : i = k := by omega
        rw [if_neg (lt_irrefl _), if_pos rfl, if_pos (by omega), m_K', m_K']; rfl
    · rcases ht with ⟨h, _⟩ | ⟨_, g1, g2, g3⟩
      · exact absurd h hπK
      refine adm_step hπ hπK h1 (Or.inl ⟨k, hk, g1, map_ne g2, fun i hi hi' => ?_, fun i hi hi' => ?_⟩) hc
      · unfold vs; rw [g3 i hi]; rfl
      · unfold vs; beta_reduce; split_ifs <;> rfl

/-! ## The instance -/
theorem cd_pow_lt {x y a : Ordinal.{0}} (h : IsCd y) (hx : x < y) : ω ^ x < y := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 hx; rwa [h.np.1] at this
theorem v_om : v (u (B := B) Om1) = nxt 0 := v_u ((B.nx B.rg.limit.pos).trans B.K_th)
/-- **For every `N ≥ 3` the functions `ψ_π^ν(a)` satisfy all assumptions on ordinals and collapses.** -/
def sys : Upper.Sys B.T N where
  Cd x := IsCd (v x)
  Reg x := RegK B.K (v x)
  Mah := Mah B
  K := tK B
  Om := u Om1
  one := t1 B
  ns := tns B
  w μ a := tpw B (tns B (tns B μ a) (t1 B))
  A := tarith B
  H := Hop B
  crd := tcrd B
  nx := tnx B
  E := DT B
  E_ord := inferInstance
  z := .nil
  lo := .sn
  Kc := Dg.cf
  coh X ν := ∀ c ∈ ν.cf, c ∈ (Hop B c).cl X
  Lt := Dg.Lt N
  m := tm B
  psi := tpsi B
  Ok := Ok B
  ns_comm a b := v_inj (by rw [v_ns, v_ns, nadd_comm])
  ns_assoc a b c := v_inj (by simp only [v_ns]; exact nadd_assoc _ _ _)
  ns_lt h := by rw [← v_lt, v_ns, v_ns]; exact nadd_lt_nadd_left (v_lt.2 h) _
  le_ns a b := by rw [← v_le, v_ns]; exact le_self_nadd
  lt_one a := by rw [← v_lt, v_ns, v_1, nadd_one]; exact Order.lt_succ _
  one_le h := by rw [← v_le, v_ns, v_1, nadd_one]; exact Order.succ_le_of_lt (v_lt.2 h)
  w_ns h1 h2 := by rw [← v_lt, v_pw] at h1 h2 ⊢; rw [v_ns]; exact np_pow _ _ h1 _ h2
  w_lt h := by
    rw [← v_lt, v_pw, v_pw, opow_lt_opow_iff_right one_lt_omega0]; simp only [v_ns]
    exact nadd_lt_nadd_right (nadd_lt_nadd_left (v_lt.2 h) _) _
  w_base μ a := by
    rw [← v_lt, v_pw]; refine lt_of_lt_of_le ?_ (right_le_opow _ one_lt_omega0)
    simp only [v_ns, v_1, nadd_one]; exact Order.lt_succ_of_le le_self_nadd
  w_arg μ a := by
    rw [← v_lt, v_pw]; refine lt_of_lt_of_le ?_ (right_le_opow _ one_lt_omega0)
    simp only [v_ns, v_1, nadd_one]; exact Order.lt_succ_of_le le_nadd_self
  w_one μ a := by
    rw [← v_lt, v_pw, v_1, ← opow_zero ω, opow_lt_opow_iff_right one_lt_omega0]
    simp only [v_ns, v_1, nadd_one]; exact Ordinal.succ_pos _
  w_small := by
    intro μ a ρ δ hμ h1 h2
    rw [← v_lt, v_pw, v_pw, opow_lt_opow_iff_right one_lt_omega0]; simp only [v_ns]
    exact nadd_lt_nadd_right ((hμ.np.2 _ (v_lt.2 h1) _ (v_lt.2 h2)).trans_le le_self_nadd) _
  reg_cd h := h.1.cd
  mah_reg := mah_reg'
  mah_K := Or.inl rfl
  reg_le_K h := by rw [← v_le, v_K]; exact h.2
  reg_om := by rw [v_om]; exact ⟨rg_nxt 0, (B.nx B.rg.limit.pos).le⟩
  om_le h := by rw [← v_le, v_om]; exact h.1.om_le
  om_not_mah := by
    have e : v (u (B := B) Om1) = Om1 := v_u ((B.nx B.rg.limit.pos).trans B.K_th)
    rintro (h | ⟨⟨π, ν, a⟩, ⟨h, h'⟩, _⟩)
    · have := congrArg v h; rw [e, v_K] at this; exact absurd this (B.nx B.rg.limit.pos).ne
    · have := congrArg v h'; rw [e, v_psi h] at this
      exact psi_nxt h.1 h.2.2 (this ▸ lt_nxt 0) this
  reg_ns h h1 h2 := by rw [← v_lt, v_ns]; exact h.1.nadd (v_lt.2 h1) (v_lt.2 h2)
  reg_one h := by rw [← v_lt, v_1]; exact h.1.sc.one_lt
  nx_reg {x} h := by rw [← v_lt, v_K] at h; show RegK _ (v (tnx B x)); rw [v_nx h]; exact ⟨rg_nxt _, (B.nx h).le⟩
  lt_nx {x} h := by rw [← v_lt] at h ⊢; rw [v_K] at h; rw [v_nx h]; exact lt_nxt _
  crd_le x := by rw [← v_le, v_crd]; exact crd_le _
  crd_cd {x} h := by
    rw [← v_le, v_om] at h
    show IsCd (v (tcrd B x)); rw [v_crd]; exact ⟨crd_crd _, (rg_nxt 0).le_crd h⟩
  le_crd {x π} h h1 := by
    rw [← v_le, v_crd]; rw [← v_lt] at h1
    by_cases hx : v x < B.K
    · rw [v_nx hx] at h1
      exact not_lt.1 fun h2 => by
        have := nxt_le h.1 h2; rw [nxt_crd] at this; exact absurd h1 (not_lt.2 this)
    · exact h.2.trans (B.rg.le_crd (not_lt.1 hx))
  crd_eq h := v_inj (by rw [v_crd]; exact h.1)
  nx_le {x μ} h h1 := by
    rw [← v_lt] at h1; rw [← v_le]
    by_cases hx : v x < B.K
    · rw [v_nx hx]; exact h.nxt_le h1
    · rw [v_nx' hx]; exact (not_lt.1 hx).trans h1.le
  reg_phi {π a b} h ha hb := by
    rw [← v_lt] at ha hb ⊢
    show v (tph B a b) < _; rw [v_ph (ha.trans_le h.2) (hb.trans_le h.2)]; exact ph_reg h ha hb
  reg_up {π a b} h ha hb := by
    rw [← v_lt] at ha hb ⊢
    show v (tup B a b) < _; rw [v_up]; exact (add_le_nadd _ _).trans_lt (h.1.nadd ha (h.1.wpow hb))
  le_up c a := by
    rw [← v_le]; show _ ≤ v (tup B c a); rw [v_up]; exact (right_le_opow _ one_lt_omega0).trans (le_add_left _ _)
  A_K := rfl
  H_mono h := ⟨fun X x hx => H_mono (st0_le (B.sh_le (v_le.2 h))) subset_rfl hx, h⟩
  H_bd _ := rfl
  good_H γ := ⟨_, ∅, st0_le (B.Z_sh _), fun X => by rw [empty_union]; rfl⟩
  one_mem _ _ := by rw [mem_Hop, v_1]; exact h_one B.rg (fun _ => B.nx) (cm_comp _) (B.sh_big _).2
  om_mem _ _ := by rw [mem_Hop, v_om]; exact h_nxt h_zero B.rg.limit.pos
  ns_mem := by intro γ X a b; rw [mem_Hop, v_ns]; exact H_add_iff B.rg.sc (cm_comp _)
  w_mem h1 h2 := by rw [mem_Hop, v_pw, v_ns, v_ns, v_1]; exact h_powA B.rg (fun _ => B.nx) (cm_comp _) (B.sh_big _).1 (h_add (h_add h1 h2) (h_one B.rg (fun _ => B.nx) (cm_comp _) (B.sh_big _).2))
  up_mem {γ X a b} h1 h2 := by
    rw [mem_Hop]; show v (tup B a b) ∈ _; rw [v_up]
    refine H_of_comp fun p hp => ?_
    rcases pc_up hp with rfl | hp
    · exact h_powA B.rg (fun _ => B.nx) (cm_comp _) (B.sh_big _).1 h2
    · exact H_comp B.rg.sc (cm_comp _) h1 p hp
  crd_mem {γ Θ lam x} h h1 h2 h3 := by
    have hΘ : CM (v '' Θ) ⊆ Iio (v lam) := cm_Iio (by rintro _ ⟨y, hy, rfl⟩; exact v_lt.2 (h1 hy))
    have h4 := (H_crd B.rg (fun _ => B.nx) h.1 hΘ h3).1 (v_le.2 h2)
    refine ⟨by rw [mem_Hop, v_crd]; exact h4, ?_⟩
    by_cases hx : v x < B.K
    · rw [mem_Hop, v_nx hx]; exact h_nxt h3 hx
    · rw [mem_Hop, v_nx' hx]; exact h_K
  z_le := Dg.nil_le
  lo_mono h := Dg.sn_mono _ _ h
  le_lo := Dg.le_sn
  lo_ne _ _ _ h := by cases h
  K_z := rfl
  K_lo _ _ _ _ := subset_rfl
  coh_mono {X Y ν} h h1 c hc := (Hop B c).mono h (h1 c hc)
  coh_z _ c hc := absurd hc id
  coh_lo _ _ _ h1 h2 h3 _ := by
    rintro c ((hc | hc) | rfl)
    exacts [h1 c hc, h2 c hc, h3]
  Lt_z _ _ h := h.ne
  Lt_mono h h1 := h.mono h1
  Lt_congr h h1 := h1.congr' h
  Lt_lo h h1 h2 := Dg.Lt.sn h h1 h2
  m_K := m_K'
  m_out _ _ h := m_out' h
  m_ne := by
    rintro π (h | ⟨⟨π, ν, a⟩, ⟨h, rfl⟩, i, h2, hN, h3⟩) h'
    · exact absurd h h'
    · exact ⟨i, h2, hN, by rw [m_eq h h2 hN]; exact h3⟩
  ok_lt h := by rw [← v_lt, v_psi h]; exact h.2.2
  ok_mah := by rintro π ν a h h1; exact Or.inr ⟨(π, ν, a), ⟨h, rfl⟩, h1⟩
  ok_m h h1 h2 := m_eq h h1 h2
  ok_cl {π ν a} h := by
    rintro x ⟨h1, h2⟩
    have h1 := mem_Hop'.1 h1
    show x < _
    rw [← v_lt]; rw [v_psi h] at h1 ⊢
    exact (psi_cand h.2.2).cl _ (H_mono (st0_le le_rfl) subset_rfl h1) (v_lt.2 h2)
  ok_in {π ν a} h := by
    rw [mem_Hop', mem_Hop', v_psi h]; exact ⟨(psi_cand h.2.2).pi, (B.sh_mem (comp_Iio _)).1 (psi_cand h.2.2).arg⟩
  ok_ge {π ν a} h := by
    have c := psi_cand h.2.2
    have e : code N B.K (vs B fun _ => Dg.nil) = 0 := code_nil
    have h1 : psi N B.K (v π) (vs B fun _ => Dg.nil) (B.sh (v a)) ≤ psi N B.K (v π) (vs B ν) (B.sh (v a)) :=
      psi_le_cand ⟨c.lt, fun _ _ _ => Mh.nil, fun _ _ _ _ hc => absurd hc id, fun _ _ _ _ hc => absurd hc id,
        fun x hx => c.cl x (H_mono (by rw [e]; exact st0_le le_rfl) subset_rfl hx), c.pi, c.arg⟩
    rw [← v_le, v_psi h, tpsi, v_u ((h1.trans_lt h.2.2).trans (v_th π))]; exact h1
  ok_mem {π ν a γ X} h h1 h2 h3 h4 := by
    rw [mem_Hop, v_psi h]
    refine h_psi h2 ((B.sh_mem (cm_comp _)).2 h3) h.1 (fun c hc => ?_) h.2.1 (st_lt.2 (Or.inl (B.sh_lt (v_lt.2 h1))))
    obtain ⟨i, hi, hi', d, hd, rfl⟩ := mem_cfv.1 hc; exact (B.sh_mem (cm_comp _)).2 (h4 i hi hi' hd)
  ok_zero {π a} h h1 h2 := ok_of h (h.1.pos1.mono fun κ _ _ i _ _ => Mh.nil) h1 h2 (fun _ _ _ _ hd => absurd hd id) fun hc => .nil hc fun _ _ _ => rfl
  ok_low h hk ht h1 h2 h3 := ok_low' B h hk ht h1 h2 h3
  ok_below {π ν a Y} hπ h1 h2 h3 h4 h5 h6 h7 h8 := by
    have hY : Y ⊆ Iio π := fun y hy => by
      have h9 := h7 hy
      rw [mem_Iio, ← v_lt] at h9 ⊢
      refine h9.trans_le ?_
      rw [tpsi, v_u ((psi_le _ _ _).trans_lt (v_th π))]; exact psi_le _ _ _
    refine ok_of (mah_reg' hπ) ((Mh.iff.1 (m_spec (B := B) (κ := π) le_rfl B.h3).1).2 _ (h4.map sv_mono) fun i hi hi' c hc => ?_) h5 h6
      (fun i hi hi' d hd => ⟨(h8 i hi hi').2.1 d hd, (h8 i hi hi').1 hd, (Hop B d).mono hY ((h8 i hi hi').2.2 d hd)⟩)
      (adm_step hπ (by rintro rfl; rw [m_K'] at h4; exact h4.ne) h5 (Or.inr ⟨B.h3, h4.map sv_mono⟩))
    change c ∈ ((ν i).map fun x => B.sh (v x)).cf at hc
    rw [Dg.cf_map] at hc; obtain ⟨d, hd, rfl⟩ := hc
    exact mem_Hs.1 ((Hop B d).mono hY ((h8 i hi hi').2.2 d hd))
  mah_par {π k γ Θ} hπ hk _ hΘ h i := by
    by_cases h1 : (∃ p, IsM B π p) ∧ 2 ≤ i ∧ i < N
    swap
    · rw [m_nil h1]; exact ⟨empty_subset _, fun c hc => absurd hc id, fun c hc => absurd hc id⟩
    obtain ⟨⟨⟨π', ν, a⟩, h2, h3⟩, hi, hi'⟩ := id h1
    have hΘ' : CM (v '' Θ) ⊆ Iio (v π) := cm_Iio (by rintro _ ⟨y, hy, rfl⟩; exact v_lt.2 (hΘ hy))
    have e : v π = psi N B.K (v π') (vs B ν) (B.sh (v a)) := by rw [h3]; exact v_psi h2
    have h4 := h; rw [mem_Hop, e] at h4
    rcases psi_inv B.rg.sc h2.1 h2.2.1 h2.2.2 h4 with h5 | ⟨_, _, h5, h6⟩
    · exact absurd (hΘ' h5) (by rw [← e]; exact fun h => lt_irrefl (v π) h)
    have e' : tm B π i = ν i := by rw [h3]; exact m_eq h2 hi hi'
    have haγ : a < γ := by
      rcases st_lt.1 h6 with h7 | ⟨_, h7⟩
      · exact v_lt.1 ((nadd_lt_nadd_iff_left _).1 h7)
      · exact absurd h7 (Ordinal.not_lt_zero _)
    have mem : ∀ c ∈ (ν i).cf, c ∈ (Hop B γ).cl Θ := fun c hc => (B.sh_mem (cm_comp _)).1 (h5 _ (mem_cfv.2 ⟨i, hi, hi', c, hc, rfl⟩))
    rw [e']
    refine ⟨mem, fun c hc => (v_le.1 ((nadd_le_nadd_iff_left _).1 (h2.2.1.le _ (mem_cfv.2 ⟨i, hi, hi', c, hc, rfl⟩)))).trans haγ.le, fun c hc => ?_⟩
    have h7 := (B.sh_mem (comp_Iio _)).1 ((m_spec (B := B) (κ := π) hi hi').2 (B.sh (v c)) (by rw [Dg.cf_map, e']; exact ⟨c, hc, rfl⟩))
    refine H_hull le_rfl ?_ (H_interp B.rg (fun _ => B.nx) (mah_reg' hπ).1 hΘ' (mem c hc) h7)
    rintro x ⟨h8, h9⟩
    obtain ⟨y, rfl⟩ := v_ex ((show x < v π from h9).trans (v_th π))
    exact sub_cm B.rg (fun _ => B.nx) _ _ ⟨y, ⟨h8, v_lt.1 h9⟩, rfl⟩
end ROCF.Own
