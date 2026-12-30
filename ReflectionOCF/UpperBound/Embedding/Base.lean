import ReflectionOCF.UpperBound.Instance
import ReflectionOCF.UpperBound.Models.AxiomFormulas
import ReflectionOCF.UpperBound.Abstract.Bound

/-!
# The language and the embedding for every `N ≥ 3`: basic notions

The files `UpperBound.Embedding.Language` … `UpperBound.Embedding.ReadOff` treat ramified set theory over the ordinals and collapsing functions of `UpperBound.Instance`.
`N` and the ordinal `K` are fixed through the class `BB`. This file provides the notions about ordinals which those files use, under the same names.
-/
namespace ROCF.ON
open Set Ordinal NaturalOps ROCF.Own
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section

/-- `N ≥ 3` and an ordinal `K` which is `(N-1)`-positive. -/
class BB where
  N : ℕ
  B : Big N
variable [BB]
abbrev T3 : Type := BB.B.T
def sys3 : Upper.Sys T3 BB.N := sys BB.B
def T3.zero : T3 := t0 BB.B
def one3 : T3 := t1 BB.B
def ns3 (a b : T3) : T3 := tns BB.B a b
/-- Additively closed ordinals `ω^e`. -/
structure P3 where
  o : T3
  pr : ∃ e : Ordinal.{0}, v o = ω ^ e
theorem o_inj {p q : P3} (h : p.o = q.o) : p = q := by cases p; cases q; congr
instance : LinearOrder P3 := LinearOrder.lift' P3.o fun _ _ => o_inj
theorem o_lt {p q : P3} : p.o < q.o ↔ p < q := Iff.rfl
theorem o_le {p q : P3} : p.o ≤ q.o ↔ p ≤ q := Iff.rfl
def pw3 (a : T3) : P3 := ⟨tpw BB.B a, v a, v_pw a⟩
/-- `ω^0`. -/
def w0 : P3 := ⟨t1 BB.B, 0, by rw [v_1, opow_zero]⟩
def K3 : P3 := ⟨tK BB.B, BB.B.K, by rw [v_K, BB.B.rg.sc.eq]⟩
def Om3 : P3 := ⟨u Om1, Om1, by rw [v_om]; exact (rg_nxt 0).sc.eq.symm⟩
def HT (γ : T3) (X : Set T3) : Set T3 := (Hop BB.B γ).cl X
def H3 (γ : T3) : Upper.Op T3 := Hop BB.B γ
def HP (γ : T3) (X : Set T3) (p : P3) : Prop := p.o ∈ HT γ X
def Cd3 (x : T3) : Prop := IsCd (v x)
def CdP (p : P3) : Prop := Cd3 p.o
def Mah3 (x : T3) : Prop := Mah BB.B x

variable {γ : T3} {X : Set T3} {x y z : T3} {p q : P3}
theorem mem_HT : x ∈ HT γ X ↔ v x ∈ H BB.N BB.B.K (st (BB.B.sh (v γ)) 0) (CM (v '' X)) := Iff.rfl
theorem HT_o : p.o ∈ HT γ X ↔ HP γ X p := Iff.rfl
theorem HT_ns : ns3 x y ∈ HT γ X ↔ x ∈ HT γ X ∧ y ∈ HT γ X := sys3.ns_mem
theorem HT_one : one3 ∈ HT γ X := sys3.one_mem _ _
theorem HT_zero : T3.zero ∈ HT γ X := by rw [mem_HT, show v T3.zero = 0 from v_0]; exact h_zero
theorem HT_K : K3.o ∈ HT γ X := by rw [mem_HT, show v K3.o = _ from v_K]; exact h_K
theorem v_pw3 : v (pw3 x).o = ω ^ v x := v_pw _
theorem pw3_mem : HP γ X (pw3 x) ↔ x ∈ HT γ X := by
  rw [← HT_o, mem_HT, mem_HT, v_pw3]; exact ⟨fun h => H_exp BB.B.rg (fun _ => BB.B.nx) (BB.B.sh_big _).2 h _ rfl, h_powA BB.B.rg (fun _ => BB.B.nx) (cm_comp _) (BB.B.sh_big _).1⟩
theorem v_ns3 : v (ns3 x y) = v x ♯ v y := v_ns _ _
theorem ns3_comm (a b : T3) : ns3 a b = ns3 b a := sys3.ns_comm a b
theorem ns3_assoc (a b c : T3) : ns3 (ns3 a b) c = ns3 a (ns3 b c) := sys3.ns_assoc a b c
theorem ns3_lt (h : y < z) : ns3 x y < ns3 x z := sys3.ns_lt h
theorem ns3_lt_l (h : x < y) : ns3 x z < ns3 y z := by rw [ns3_comm x, ns3_comm y]; exact ns3_lt h
theorem ns3_le (h : y ≤ z) : ns3 x y ≤ ns3 x z := by
  rcases h.lt_or_eq with h | rfl
  exacts [(ns3_lt h).le, le_rfl]
theorem le_ns3 (a b : T3) : a ≤ ns3 a b := sys3.le_ns a b
theorem lt_one3 (a : T3) : a < ns3 a one3 := sys3.lt_one a
theorem one_le3 (h : x < y) : ns3 x one3 ≤ y := sys3.one_le h
theorem zero_le' (x : T3) : T3.zero ≤ x := by rw [← v_le]; show v (t0 _) ≤ _; rw [v_0]; exact Ordinal.zero_le _
theorem zero_ns (x : T3) : ns3 T3.zero x = x := v_inj (by rw [v_ns3]; show v (t0 _) ♯ _ = _; rw [v_0, zero_nadd])
theorem ns3_zero (x : T3) : ns3 x T3.zero = x := by rw [ns3_comm]; exact zero_ns x
theorem zero_lt_o (p : P3) : T3.zero < p.o := by
  rw [← v_lt]; show v (t0 _) < _; rw [v_0]
  obtain ⟨e, h⟩ := p.pr; rw [h]; exact opow_pos _ omega0_pos
theorem w0_le (p : P3) : w0 ≤ p := by
  show t1 _ ≤ p.o; rw [← v_le, v_1]; exact Order.one_le_iff_pos.2 ((Ordinal.zero_le _).trans_lt (v_lt.2 (zero_lt_o p)))
theorem ns3_o (h : x < p.o) (h' : y < p.o) : ns3 x y < p.o := by
  obtain ⟨e, he⟩ := p.pr
  rw [← v_lt, he] at h h' ⊢; rw [v_ns3]; exact np_pow e _ h _ h'
theorem succ_lt (h : x < p.o) (hp : w0 < p) : ns3 x one3 < p.o := ns3_o h (o_lt.2 hp)
theorem le_pw3 (x : T3) : x ≤ (pw3 x).o := by rw [← v_le]; show _ ≤ v (tpw _ _); rw [v_pw]; exact right_le_opow _ one_lt_omega0
theorem pw3_lt (h : x < y) : pw3 x < pw3 y := by
  show tpw _ _ < tpw _ _; rw [← v_lt, v_pw, v_pw, opow_lt_opow_iff_right one_lt_omega0]; exact v_lt.2 h
theorem CdP.sc' (h : CdP p) : v p.o = ω ^ v p.o ∧ (1 : Ordinal.{0}) < v p.o := by
  have h2 := IsCd.np h
  exact ⟨h2.1.symm, (rg_nxt 0).sc.one_lt.trans_le h.2⟩
theorem w0_lt (h : CdP p) : w0 < p := by show t1 _ < p.o; rw [← v_lt, v_1]; exact h.sc'.2
theorem pw3_ep (h : CdP p) : pw3 p.o = p := o_inj (v_inj (by show v (tpw _ _) = _; rw [v_pw]; exact h.sc'.1.symm))
theorem pw3_lt_cd (hp : CdP p) (h : x < p.o) : pw3 x < p := by have := pw3_lt h; rwa [pw3_ep hp] at this
theorem K_cd : CdP K3 := by show IsCd (v (tK _)); rw [v_K]; exact BB.B.rg.cd
theorem Om_cd : CdP Om3 := by show IsCd (v (u Om1)); rw [v_om]; exact (rg_nxt 0).cd
/-- A cardinal as an additively closed ordinal. -/
def Cd3.toP {x : T3} (h : Cd3 x) : P3 := ⟨x, v x, (IsCd.np h).1.symm⟩
end
end ROCF.ON
