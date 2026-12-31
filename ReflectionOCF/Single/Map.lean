import ReflectionOCF.Single.Closure
import ReflectionOCF.Single.Exponents
import ReflectionOCF.Single.Subterms

/-!
# From terms for `ψ` to values of `C`

`dat x`: the value `v` of the term `x`; if `x` is `K` or a collapse, then `v = C(r + T^g, b)`. Stages `(s, d)` become `SU s d`, coefficients `c` of degrees become `Rs c`.
`Iv`: the invariants of an index. `tr`: hulls are transferred from `ψ` to `C`; `rtr`: back.
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single
open Nt (Tt Lg ev nu Vq PsL lg_ps crL sbL cmL arL anL rt Sub)
open Nt.Tt
open Own (Big Deg cfs)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
variable {T : Ordinal.{0}} {N : ℕ}

def Kh (T : Ordinal.{0}) (N : ℕ) : Ordinal.{0} := C T (twr T (N - 1)) 0
def Lam (T : Ordinal.{0}) (N : ℕ) : Ordinal.{0} := C T T (Kh T N)
structure Dt where
  v : Ordinal.{0}
  r : Ordinal.{0}
  g : Ordinal.{0}
  b : Ordinal.{0}
def mk3 (T r g b : Ordinal.{0}) : Dt := ⟨C T (r + T ^ g) b, r, g, b⟩
open Classical in
def dat (T : Ordinal.{0}) (B : Big N) (β : Ordinal.{0}) : Tt → Dt
  | .oo => ⟨0, 0, 0, 0⟩
  | .cons p r => ⟨(dat T B β p).v + (dat T B β r).v, 0, 0, 0⟩
  | .kk => mk3 T 0 (twr T (N - 2)) 0
  | .w x => ⟨ω ^ (dat T B β x).v, 0, 0, 0⟩
  | .nx m => mk3 T (T * (dat T B β m).v) 1 (dat T B β m).v
  | .ps π d s => mk3 T (nr T (dat T B β π).r (dat T B β π).g (SU T (Lam T N) (dat T B β s).v (dat T B β d).v))
      (Os T (fun c => if h : ∃ x : Tt, (x.isO ∧ Lg B β x ∧ ev B x = c) ∧ x.sz < π.sz + d.sz + s.sz + 1 then Rs T (Lam T N) (dat T B β h.choose).v else 0) N (nu B d) 2) (dat T B β π).b
termination_by x => x.sz
decreasing_by
  all_goals first
    | exact h.choose_spec.2
    | (simp only [Tt.sz]; omega)

variable (hL : Large T) {B : Big N} {β : Ordinal.{0}}
local notation "Λ" => Lam T N
local notation:max "V[" x "]" => Dt.v (dat T B β x)
local notation:max "R[" x "]" => Dt.r (dat T B β x)
local notation:max "E[" x "]" => Dt.g (dat T B β x)
local notation:max "W[" x "]" => Dt.b (dat T B β x)
local notation:max "U[" s ", " d "]" => SU T (Lam T N) (Dt.v (dat T B β s)) (Dt.v (dat T B β d))

open Classical in
/-- Codes of coefficients. -/
def Fc (T : Ordinal.{0}) (B : Big N) (β c : Ordinal.{0}) : Ordinal.{0} := if h : ∃ x : Tt, x.isO ∧ Lg B β x ∧ ev B x = c then Rs T (Lam T N) (dat T B β h.choose).v else 0
theorem Fc_eq {x : Tt} (h1 : x.isO) (h2 : Lg B β x) : Fc T B β (ev B x) = Rs T Λ V[x] := by
  have h : ∃ y : Tt, y.isO ∧ Lg B β y ∧ ev B y = ev B x := ⟨x, h1, h2, rfl⟩
  unfold Fc; rw [dif_pos h, Nt.ev_inj h.choose_spec.2.1 h2 h.choose_spec.1 h1 h.choose_spec.2.2]
theorem dat_oo : V[oo] = 0 := by rw [dat]
theorem dat_cons (p r : Tt) : V[cons p r] = V[p] + V[r] := by rw [dat]
theorem dat_w (x : Tt) : V[w x] = ω ^ V[x] := by rw [dat]
theorem dat_kk : dat T B β kk = mk3 T 0 (twr T (N - 2)) 0 := by rw [dat]
theorem dat_nx (m : Tt) : dat T B β (nx m) = mk3 T (T * V[m]) 1 V[m] := by rw [dat]
theorem dat_ps {π d s : Tt} (h : PsL B β π d s) : dat T B β (ps π d s) = mk3 T (nr T R[π] E[π] U[s, d]) (Os T (Fc T B β) N (nu B d) 2) W[π] := by
  have h3 := B.h3
  rw [dat]
  congr 1
  refine Os_congr (T := T) (N := N) (fun i hi c hc hi2 => ?_) _ 2 le_rfl le_rfl (by omega)
  obtain ⟨x, h1, h2, h4, h5, _⟩ := Nt.cf_sz h.dO h.dL h.vq (c := c) ⟨i, hi2, hi, hc⟩
  subst h4
  have hx : ∃ y : Tt, (y.isO ∧ Lg B β y ∧ ev B y = ev B x) ∧ y.sz < π.sz + d.sz + s.sz + 1 := ⟨x, ⟨h1, h2, rfl⟩, by omega⟩
  rw [Fc_eq h1 h2]
  rw [dif_pos hx, Nt.ev_inj hx.choose_spec.1.2.1 h2 hx.choose_spec.1.1 h1 hx.choose_spec.1.2.2]

/-- Indices. -/
def Ix (p : Tt) : Prop := p.isC ∨ p = kk
theorem Ix.P {p : Tt} (h : Ix p) : p.isP := by rcases h with h | rfl; exacts [h.isP, trivial]

section
include hL
theorem Kh_facts (hN : 3 ≤ N) : Kh T N < Λ ∧ Λ < T ∧ IsLimit Λ ∧ (∀ x < Λ, ω ^ x < Λ) ∧ 0 < Kh T N := by
  have hT := hL.one
  have E1 : Ex T (twr T (N - 1)) := twr_G hL (X := univ) trivial _
  have E2 : Ex T T := by have := twr_G hL (X := univ) trivial 1; rwa [twr_one] at this
  have k1 := C_lt hL E1 hL.limit.pos
  have k2 := C_lt hL E2 k1
  have k3 := C_eps hL E2 hL.limit.pos k1 fun x hx => hx.trans k2
  exact ⟨(C_mem hL E2 k1).1, k2, k3.1, k3.2, (C_mem hL E1 hL.limit.pos).1⟩
theorem Lam_add (hN : 3 ≤ N) {x y : Ordinal.{0}} (hx : x < Λ) (hy : y < Λ) : x + y < Λ := by
  obtain ⟨_, _, h1, h2, _⟩ := Kh_facts hL hN
  exact (Ordinal.add_le_nadd _ _).trans_lt (np_eps ⟨h1, h2⟩ _ hx _ hy)
theorem twr_su : ∀ n, Su T (twr T n)
  | 0 => by have := Su.add (T := T) .zero .zero (dvd_zero _); rwa [opow_zero, zero_add] at this
  | n + 1 => by have := Su.add (T := T) (twr_su n) .zero (dvd_zero _); rwa [zero_add] at this
theorem twr_two (hN : 3 ≤ N) : T ^ twr T (N - 2) = twr T (N - 1) := by
  rw [show N - 1 = N - 2 + 1 by omega]; rfl
theorem twr_gt (hN : 3 ≤ N) : T ≤ twr T (N - 2) := by
  obtain ⟨k, hk⟩ : ∃ k, N - 2 = k + 1 := ⟨N - 3, by omega⟩
  rw [hk]; show T ≤ T ^ twr T k
  exact left_le_opow T (Ordinal.pos_iff_ne_zero.2 (twr_ne hL k))
theorem G_Tm {X : Set Ordinal.{0}} {δ : Ordinal.{0}} (h1 : 1 ∈ X) (hδ : δ < T) (h : δ ∈ X) : G T X (T * δ) := by
  rcases eq_or_ne δ 0 with rfl | h0
  · rw [mul_zero]; exact .zero
  · have := (G.mul hL.one (e := 1) (Ordinal.pos_iff_ne_zero.2 h0) hδ).2 ⟨G.of_lt hL.one h1, h⟩; rwa [opow_one] at this
theorem G_Tm_inv {X : Set Ordinal.{0}} {δ : Ordinal.{0}} (hδ : δ < T) (h : G T X (T * δ)) : δ = 0 ∨ δ ∈ X := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  exact ((G.mul hL.one (e := 1) (Ordinal.pos_iff_ne_zero.2 h0) hδ).1 (by rwa [opow_one])).2
theorem Lam_mem {S κ : Ordinal.{0}} (hS : 1 < S) : Kh T N ∈ H T S (Iio κ) ∧ Λ ∈ H T S (Iio κ) := by
  have h1 : (1 : Ordinal.{0}) ∈ H T S (Iio κ) ∩ Iio S := ⟨one_mem hL, hS⟩
  have h2 : Kh T N ∈ H T S (Iio κ) := h_C hL.one (twr_G hL h1 _) (h_zero hL.one)
  refine ⟨h2, h_C hL.one ?_ h2⟩
  have := twr_G hL (T := T) h1 1; rwa [twr_one] at this
end

/-! ## Invariants -/
variable (T B β) in
def Mon (n : ℕ) : Prop :=
  ∀ x y : Tt, x.sz ≤ n → y.sz ≤ n → Lg B β x → Lg B β y → (x.isO ∧ y.isO ∨ x.isP ∧ y.isP) → ev B x < ev B y → V[x] < V[y]
theorem Mon.le {n : ℕ} (h : Mon T B β n) {x y : Tt} (h1 : x.sz ≤ n) (h2 : y.sz ≤ n) (hx : Lg B β x) (hy : Lg B β y) (hO : x.isO ∧ y.isO ∨ x.isP ∧ y.isP) (h3 : ev B x ≤ ev B y) : V[x] ≤ V[y] := by
  rcases h3.lt_or_eq with h3 | h3
  · exact (h x y h1 h2 hx hy hO h3).le
  · rw [Nt.ev_inj' hx hy hO h3]
variable (T B β) in
structure Iv (p : Tt) : Prop where
  ar : Ar T R[p] E[p]
  val : V[p] = C T (R[p] + T ^ E[p]) W[p]
  wT : W[p] < T
  lt : V[p] ≤ Kh T N
  ltK : p.isC → V[p] < Kh T N
  al : Λ ≤ R[p] + T ^ E[p]
  jj : ∀ π d s, p = ps π d s → ∀ i, 2 ≤ i → i < N → Jj T (Fc T B β) N (nu B d) i
  ne : Rg (ev B p) → E[p] ≠ 0
  cS : ∀ u, IsLimit u → Λ < u → (∀ π d s, p = ps π d s → U[s, d] < u) → G T (Iio u) R[p] ∧ G T (Iio u) E[p]
variable (T B β) in
/-- All terms up to a size. -/
def IV (k : ℕ) : Prop := ∀ x : Tt, x.sz ≤ k → Lg B β x → V[x] < Λ ∧ (Ix x → Iv T B β x)
section
include hL
theorem Iv.lim {p : Tt} (h : Iv T B β p) : IsLimit V[p] ∧ ∀ x < V[p], ω ^ x < V[p] := by
  have hE := h.ar.ex hL.one hL.limit
  rw [h.val]
  refine C_eps hL hE (((Kh_facts hL B.h3).2.2.1.pos).trans_le h.al) h.wT fun x hx => ?_
  rw [← h.val] at hx
  exact ((hx.trans_le h.lt).trans (Kh_facts hL B.h3).1).trans_le h.al
theorem Iv.co {p : Tt} (h : Iv T B β p) : W[p] < V[p] ∧ Co T V[p] (R[p] + T ^ E[p]) := by
  obtain ⟨h1, h2, _⟩ := C_mem hL (h.ar.ex hL.one hL.limit) h.wT
  rw [← h.val] at h1 h2; exact ⟨h1, h2⟩
theorem Iv.vT {p : Tt} (h : Iv T B β p) : V[p] < T := (h.lt.trans_lt (Kh_facts hL B.h3).1).trans (Kh_facts hL B.h3).2.1
theorem Iv.co2 {p : Tt} (h : Iv T B β p) : G T (Q (H T) V[p]) R[p] ∧ G T (Q (H T) V[p]) E[p] :=
  (G.addp hL.one hL.limit (Q_cls hL (h.lim hL).1 (h.vT hL).le) h.ar.r h.ar.d).1 (h.co hL).2
theorem iv_kk : Iv T B β kk := by
  have hT := hL.one; have hN := B.h3
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL hN
  have e : (0 : Ordinal.{0}) + T ^ twr T (N - 2) = twr T (N - 1) := by rw [zero_add, twr_two hL hN]
  refine ⟨?_, ?_, ?_, ?_, fun h => absurd h id, ?_, ?_, ?_, ?_⟩ <;> (try rw [dat_kk]) <;> (try simp only [mk3])
  · exact ⟨.zero, twr_su hL _, dvd_zero _⟩
  · exact hL.limit.pos
  · rw [e]; exact le_rfl
  · rw [e]; refine k2.le.trans ((twr_gt hL hN).trans ?_); rw [← twr_two hL hN]; exact right_le_opow _ hT
  · rintro π d s h; cases h
  · exact fun _ => twr_ne hL _
  · exact fun u hu h1 _ => ⟨.zero, twr_G hL (show (1 : Ordinal.{0}) < u from hu.one_lt) _⟩
theorem iv_nx {m : Tt} (hm : V[m] < Kh T N) : Iv T B β (nx m) := by
  have hT := hL.one; have hN := B.h3; have hl := hL.limit
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL hN
  have mΛ := hm.trans k1
  have mT := mΛ.trans k2
  have hd : T ^ (1 : Ordinal.{0}) ∣ T * V[m] := by rw [opow_one]; exact dvd_mul_right _ _
  have h1 : Su T 1 := by have := twr_su hL 0; exact this
  have hr : G T univ (T * V[m]) := G_Tm hL trivial mT trivial
  have hlt : C T (T * V[m] + T ^ (1 : Ordinal.{0})) V[m] < Kh T N := by
    have c := C_mem hL (twr_G hL (X := univ) trivial (N - 1)) hl.pos
    have kl : IsLimit (Kh T N) := by have := (iv_kk hL (B := B) (β := β)).lim hL; rw [(iv_kk hL (B := B) (β := β)).val, dat_kk] at this; simp only [mk3] at this; rw [zero_add, twr_two hL hN] at this; exact this.1
    refine C_closed hL (twr_G hL (X := univ) trivial _) hl.pos ?_ ?_ hm
    · rw [← twr_two hL hN, opow_one, ← mul_succ]
      calc T * Order.succ V[m] < T * T := (mul_lt_mul_iff_left (zero_lt_one.trans hT)).2 (hl.succ_lt mT)
        _ = T ^ Order.succ (1 : Ordinal.{0}) := by rw [opow_succ, opow_one]
        _ ≤ _ := opow_le_opow_right (zero_lt_one.trans hT) (Order.succ_le_of_lt (hT.trans_le (twr_gt hL hN)))
    · have hQ := Q_cls hL kl (k1.trans k2).le
      exact (G.addp hT hl hQ hr hd).2 ⟨G_Tm hL hQ.s.1 mT (Q_lt hT hm), G.of_lt hT hQ.s.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try rw [dat_nx]) <;> (try simp only [mk3])
  · exact ⟨hr, h1, hd⟩
  · exact mT
  · exact hlt.le
  · exact fun _ => hlt
  · rw [opow_one]; exact k2.le.trans (le_add_left _ _)
  · rintro π d s h; cases h
  · exact fun _ => one_ne_zero
  · exact fun u hu h2 _ => ⟨G_Tm hL (show (1 : Ordinal.{0}) < u from hu.one_lt) mT (mΛ.trans h2), G.of_lt hT (show (1 : Ordinal.{0}) < u from hu.one_lt)⟩
/-- Principal terms have values `ω^y`. -/
theorem exq {k : ℕ} (hI : IV T B β k) {q : Tt} (hq : q.isP) (hk : q.sz ≤ k) (h : Lg B β q) : ∃ y, V[q] = ω ^ y ∧ y < Λ ∧ (y = V[q] ∨ ∃ v, q = w v ∧ y = V[v]) := by
  have key : Ix q → ∃ y, V[q] = ω ^ y ∧ y < Λ ∧ (y = V[q] ∨ ∃ v, q = w v ∧ y = V[v]) := fun hi =>
    ⟨V[q], (eps_eq (((hI q hk h).2 hi).lim hL)).symm, (hI q hk h).1, Or.inl rfl⟩
  cases q with
  | w v => exact ⟨V[v], dat_w v, (hI v (by simp only [Tt.sz] at hk; omega) h.2.1).1, Or.inr ⟨v, rfl, rfl⟩⟩
  | kk => exact key (Or.inr rfl)
  | nx m => exact key (Or.inl trivial)
  | ps π d s => exact key (Or.inl trivial)
  | _ => exact absurd hq id
end

/-! ## Transfer of hulls -/
theorem mem_szP {q x : Tt} (h : Mem q x) : q.sz < x.sz := Nt.Mem.sz h
/-- Coefficients of the degree of a collapse. -/
theorem cf_ex {π d s : Tt} (h : PsL B β π d s) {i : ℕ} (hi : 2 ≤ i) (hi' : i < N) {c : Ordinal.{0}} (hc : c ∈ (nu B d i).cf) :
    ∃ x : Tt, x.isO ∧ Lg B β x ∧ ev B x = c ∧ x.sz < d.sz ∧ Sub x d ∧ c ≤ ev B s ∧ Fc T B β c = Rs T Λ V[x] := by
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := Nt.cf_sz h.dO h.dL h.vq (c := c) ⟨i, hi, hi', hc⟩
  refine ⟨x, h1, h2, h3, h4, h5, (h.ad.cf i hi hi' c hc).2, ?_⟩
  rw [← h3]; exact Fc_eq h1 h2
section
variable {n k : ℕ}
include hL
/-- Sums in hulls. -/
theorem sum_mem {S κ : Ordinal.{0}} (hM : Mon T B β n) (hI : IV T B β n) (hS : Λ < S) : ∀ {x : Tt}, x.sz ≤ n → x.isO → Lg B β x →
    (∀ q, Mem q x → ∃ y, V[q] = ω ^ y ∧ y < Λ ∧ y ∈ H T S (Iio κ)) → ∀ A, A ∈ H T S (Iio κ) → A < Λ → (∀ q, Mem q x → A = 0 ∨ V[q] ≤ A) → A + V[x] ∈ H T S (Iio κ) := by
  obtain ⟨_, k2, _⟩ := Kh_facts hL B.h3
  intro x
  induction x with
  | oo => intro _ _ _ _ A hA _ _; rw [dat_oo, add_zero]; exact hA
  | cons p r _ ih =>
    intro hn _ hx hq A hA hAΛ hle
    simp only [Tt.sz] at hn
    obtain ⟨y, h1, h2, h3⟩ := hq p (Or.inl rfl)
    have hp := (hI p (by omega) hx.2.1).1
    have hA' : A + V[p] ∈ H T S (Iio κ) := by
      rcases hle p (Or.inl rfl) with h0 | h0
      · rw [h0, zero_add, h1]; exact mem_pow hL (h2.trans k2) h3 (h2.trans hS)
      · rw [h1] at h0 ⊢; exact mem_add hL hA (hAΛ.trans k2) h3 (h2.trans hS) ((right_le_opow y one_lt_omega0).trans h0)
    rw [dat_cons, ← add_assoc]
    refine ih (by omega) hx.2.2.1 hx.2.2.2.1 (fun q h => hq q (Or.inr h)) _ hA' (Lam_add hL B.h3 hAΛ hp) fun q h => Or.inr ?_
    have hqL := Nt.Mem.lg hx.2.2.2.1 h
    exact (hM.le (by have := mem_szP h; omega) (by omega) hqL.2 hx.2.1 (Or.inr ⟨hqL.1, hx.1⟩) (hx.2.2.2.2 q h)).trans (le_add_left _ _)
  | _ => intro _ h; exact absurd h id
/-- **From `ψ` to `C`.** -/
theorem tr (hM : Mon T B β n) (hIn : IV T B β n) (hI : IV T B β k) (hk : k ≤ n + 1) {t t' S : Ordinal.{0}} (hS : Λ < S) (hSl : IsLimit S) (ht : t' ≤ T) :
    ∀ m, ∀ z : Tt, z.sz ≤ m → z.sz ≤ k → Lg B β z → (z.isO → z.sz ≤ n) → (∀ e ∈ crL B t z, V[e] < t') → (∀ π d s, ps π d s ∈ sbL B t z → U[s, d] < S) →
      V[z] ∈ H T S (Iio t') ∧ (Ix z → t ≤ ev B z → G T (H T S (Iio t') ∩ Iio S) R[z] ∧ G T (H T S (Iio t') ∩ Iio S) E[z] ∧ W[z] ∈ H T S (Iio t')) := by
  have hT := hL.one; have hl := hL.limit
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  have hS1 : 1 < S := hSl.one_lt
  have h1 : (1 : Ordinal.{0}) ∈ H T S (Iio t') ∩ Iio S := ⟨one_mem hL, hS1⟩
  have hX := H_cls hL (S := S) (κ := t') hSl ht
  obtain ⟨m1, m2⟩ := Lam_mem hL (N := N) (κ := t') hS1
  -- values from data
  have val : ∀ {p : Tt}, Iv T B β p → G T (H T S (Iio t') ∩ Iio S) R[p] ∧ G T (H T S (Iio t') ∩ Iio S) E[p] ∧ W[p] ∈ H T S (Iio t') → V[p] ∈ H T S (Iio t') := fun h h' => by
    rw [h.val]; exact h_C hT ((G.addp hT hl hX h.ar.r h.ar.d).2 ⟨h'.1, h'.2.1⟩) h'.2.2
  intro m
  induction m with
  | zero => intro z hz; have := z.sz_pos; omega
  | succ m ih =>
    intro z hm hz hLz hO hc hs
    have nI : ∀ {p : Tt}, ¬ Ix p → ∀ {P : Prop}, Ix p → P := fun h _ h' => absurd h' h
    cases z with
    | oo => exact ⟨by rw [dat_oo]; exact h_zero hT, nI (by simp [Ix, isC])⟩
    | kk =>
      have h2 : G T (H T S (Iio t') ∩ Iio S) R[kk] ∧ G T (H T S (Iio t') ∩ Iio S) E[kk] ∧ W[kk] ∈ H T S (Iio t') := by
        rw [dat_kk]; exact ⟨.zero, twr_G hL h1 _, h_zero hT⟩
      exact ⟨val (iv_kk hL) h2, fun _ _ => h2⟩
    | w x =>
      simp only [Tt.sz] at hm hz
      refine ⟨?_, nI (by simp [Ix, isC])⟩
      have hx := (hI x (by omega) hLz.2.1).1
      rw [dat_w]; exact mem_pow hL (hx.trans k2) (ih x (by omega) (by omega) hLz.2.1 (fun _ => by omega) hc hs).1 (hx.trans hS)
    | cons p r =>
      refine ⟨?_, nI (by simp [Ix, isC])⟩
      have := sum_mem hL hM hIn hS (κ := t') (hO trivial) trivial hLz (fun q hq => ?_) 0 (h_zero hT) k3.pos fun _ _ => Or.inl rfl
      · rwa [zero_add] at this
      · have q1 := mem_szP hq
        obtain ⟨q2, q3⟩ := Nt.Mem.lg hLz hq
        have qs := Nt.mem_sub hq
        obtain ⟨y, y1, y2, y3⟩ := exq hL hI q2 (by omega) q3
        refine ⟨y, y1, y2, ?_⟩
        have hc' : ∀ e ∈ crL B t q, V[e] < t' := fun e he => hc e (qs.cr he)
        have hs' : ∀ π d s, ps π d s ∈ sbL B t q → U[s, d] < S := fun π d s he => hs π d s (qs.sb he)
        rcases y3 with rfl | ⟨v, rfl, rfl⟩
        · exact (ih q (by omega) (by omega) q3 (fun _ => by have := hO trivial; omega) hc' hs').1
        · have q4 : v.sz < (w v).sz := by simp only [Tt.sz]; omega
          exact (ih v (by omega) (by omega) q3.2.1 (fun _ => by have := hO trivial; omega) hc' hs').1
    | nx m0 =>
      simp only [Tt.sz] at hm hz
      by_cases h3 : ev B (nx m0) < t
      · exact ⟨H_sub hT (hc _ (by rw [crL, if_pos h3]; simp)), fun _ h => absurd h3 h.not_lt⟩
      have hiv := (hI (nx m0) (by simp only [Tt.sz]; omega) hLz).2 (Or.inl trivial)
      have hx := (hI m0 (by omega) hLz.2.1).1
      have h4 := (ih m0 (by omega) (by omega) hLz.2.1 (fun _ => by omega) (fun e he => hc e (by rw [crL, if_neg h3]; exact he))
        (fun π d s he => hs π d s (by rw [sbL, if_neg h3]; exact List.mem_cons_of_mem _ he))).1
      have h2 : G T (H T S (Iio t') ∩ Iio S) R[nx m0] ∧ G T (H T S (Iio t') ∩ Iio S) E[nx m0] ∧ W[nx m0] ∈ H T S (Iio t') := by
        rw [dat_nx]; exact ⟨G_Tm hL h1 (hx.trans k2) ⟨h4, hx.trans hS⟩, G.of_lt hT h1, h4⟩
      exact ⟨val hiv h2, fun _ _ => h2⟩
    | ps π d s =>
      have h := lg_ps.1 hLz
      simp only [Tt.sz] at hm hz
      have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
      by_cases h3 : ev B (ps π d s) < t
      · exact ⟨H_sub hT (hc _ (by rw [crL, if_pos h3]; simp)), fun _ h => absurd h3 h.not_lt⟩
      have hiv := (hI (ps π d s) (by simp only [Tt.sz]; omega) hLz).2 (Or.inl trivial)
      have hivπ := (hI π (by omega) h.pL).2 h.idx
      have ed := (hI d (by omega) h.dL).1; have es := (hI s (by omega) h.sL).1
      have hc' : ∀ e, e ∈ crL B t π ∨ e ∈ crL B t d ∨ e ∈ crL B t s → V[e] < t' := fun e he => hc e (by
        rw [crL, if_neg h3]; simp only [List.mem_append]; tauto)
      have hs' : ∀ π1 d1 s1, ps π1 d1 s1 ∈ sbL B t π ∨ ps π1 d1 s1 ∈ sbL B t d ∨ ps π1 d1 s1 ∈ sbL B t s → U[s1, d1] < S := fun π1 d1 s1 he => hs _ _ _ (by
        rw [sbL, if_neg h3]; simp only [List.mem_cons, List.mem_append]; tauto)
      have hU : U[s, d] < S := hs π d s (by rw [sbL, if_neg h3]; simp)
      have g1 := (ih π (by omega) (by omega) h.pL (fun _ => by omega) (fun e he => hc' e (Or.inl he)) (fun _ _ _ he => hs' _ _ _ (Or.inl he))).2 h.idx ((not_lt.1 h3).trans h.lt.le)
      have g2 := (ih d (by omega) (by omega) h.dL (fun _ => by omega) (fun e he => hc' e (Or.inr (Or.inl he))) (fun _ _ _ he => hs' _ _ _ (Or.inr (Or.inl he)))).1
      have g3 := (ih s (by omega) (by omega) h.sL (fun _ => by omega) (fun e he => hc' e (Or.inr (Or.inr he))) (fun _ _ _ he => hs' _ _ _ (Or.inr (Or.inr he)))).1
      have h2 : G T (H T S (Iio t') ∩ Iio S) R[ps π d s] ∧ G T (H T S (Iio t') ∩ Iio S) E[ps π d s] ∧ W[ps π d s] ∈ H T S (Iio t') := by
        have hJ := hiv.jj π d s rfl
        rw [dat_ps h]
        refine ⟨hivπ.ar.nr_mem hT hl (hivπ.ne h.rg.1) (SU_T hL k2 k3 es ed) hX g1.1 g1.2.1 ⟨SU_mem hL k2 k3 hS m2 es g3 ed g2, hU⟩, ?_, g1.2.2⟩
        refine (Os_su hT hl _ 2 le_rfl (by have := B.h3; omega) fun i hi hi' => ⟨hJ i hi hi', fun c hcc => ?_⟩).2 _ hX fun i hi hi' c hcc => ?_
        · obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := cf_ex (T := T) h hi hi' hcc
          rw [x7]; exact (Rs_gt hL k2 (hI x (by omega) x2).1).2.1
        · obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := cf_ex (T := T) h hi hi' hcc
          have ex := (hI x (by omega) x2).1
          have g4 := (ih x (by omega) (by omega) x2 (fun _ => by omega) (fun e he => hc' e (Or.inr (Or.inl (x5.cr he)))) (fun _ _ _ he => hs' _ _ _ (Or.inr (Or.inl (x5.sb he))))).1
          rw [x7]
          refine ⟨Rs_mem hL k2 k3 hS m2 ex g4, (Rs_le hL k2 (hM.le (by omega) (by omega) x2 h.sL (Or.inl ⟨x1, h.sO⟩) (by rw [x3]; exact x6)) es).trans_lt ((Rs_lt_SU hL k2 k3 es ed).trans hU)⟩
      exact ⟨val hiv h2, fun _ _ => h2⟩
/-- The stages and coefficients of a chain are coherent. -/
theorem step_co (hM : Mon T B β n) (hI : IV T B β n) {x π d s : Tt} (hx : x.isC) (hLx : Lg B β x) (hxn : x.sz ≤ n + 1) (hγ : ps π d s = x ∨ ps π d s ∈ anL x) (hsz : (ps π d s).sz ≤ x.sz)
    {t t' : Ordinal.{0}} (ht : ev B x ≤ t) (ht' : t' ≤ T) (hE : ∀ e : Tt, e.isC → Lg B β e → e.sz < x.sz → ev B e < t → V[e] < t') :
    U[s, d] ∈ Q (H T) t' ∧ ∀ i, 2 ≤ i → i < N → ∀ c ∈ (nu B d i).cf, Fc T B β c ∈ Q (H T) t' := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := Kh_facts hL B.h3
  have hp : Lg B β (ps π d s) := by rcases hγ with h | h; exacts [h ▸ hLx, (Nt.anL_L hLx h).2.1]
  have h := lg_ps.1 hp
  simp only [Tt.sz] at hsz
  have p1 := π.sz_pos; have p2 := d.sz_pos; have p3 := s.sz_pos
  have ed := (hI d (by omega) h.dL).1; have es := (hI s (by omega) h.sL).1
  have cr : ∀ z : Tt, z.sz < x.sz → Lg B β z → ∀ e ∈ crL B t z, V[e] < t' := fun z hz hLz e he => by
    obtain ⟨e1, e2, e3, e4⟩ := Nt.crL_L hLz he
    exact hE e e1 e2 (by omega) e3
  have sbs : ∀ z : Tt, Lg B β z → ∀ π1 d1 s1, ps π1 d1 s1 ∈ sbL B t z → s1.sz < z.sz ∧ d1.sz < z.sz ∧ s1.isO ∧ Lg B β s1 ∧ Lg B β d1 := fun z hLz π1 d1 s1 he => by
    obtain ⟨_, e2, _, e4⟩ := Nt.sbL_L hLz he
    have := lg_ps.1 e2
    simp only [Tt.sz] at e4
    exact ⟨by omega, by omega, this.sO, this.sL, this.dL⟩
  have key : ∀ z : Tt, z = d ∨ z = s → V[z] ∈ H T U[s, d] (Iio t') := fun z hz => by
    have hzL : Lg B β z := by rcases hz with rfl | rfl; exacts [h.dL, h.sL]
    have hzs : z.sz ≤ n ∧ z.sz < x.sz := by rcases hz with rfl | rfl <;> omega
    refine (tr hL hM hI hI (by omega) (gt_SU hL k2 k3 es ed) (SU_lim hL k2 k3 es ed) ht' _ z le_rfl hzs.1 hzL (fun _ => hzs.1) (cr z hzs.2 hzL) fun π1 d1 s1 he => ?_).1
    obtain ⟨a1, a2, a3, a4, a5⟩ := sbs z hzL _ _ _ he
    exact SU_lt hL k2 k3 (Or.inl (hM s1 s (by omega) (by omega) a4 h.sL (Or.inl ⟨a3, h.sO⟩) (Nt.chain_s hx hLx hγ ht hz he))) es (hI d1 (by omega) a5).1 ed
  refine ⟨SU_mem hL k2 k3 (gt_SU hL k2 k3 es ed) (Lam_mem hL (SU_lim hL k2 k3 es ed).one_lt).2 es (key s (Or.inr rfl)) ed (key d (Or.inl rfl)), fun i hi hi' c hc => ?_⟩
  obtain ⟨y, x1, x2, x3, x4, x5, x6, x7⟩ := cf_ex (T := T) h hi hi' hc
  have ey := (hI y (by omega) x2).1
  obtain ⟨r1, r2, r3, _⟩ := Rs_gt hL k2 ey
  rw [x7]
  refine Rs_mem hL k2 k3 r1 (Lam_mem hL r3.one_lt).2 ey (tr hL hM hI hI (by omega) r1 r3 ht' _ y le_rfl (by omega) x2 (fun _ => by omega) (cr y (by omega) x2) fun π1 d1 s1 he => ?_).1
  obtain ⟨a1, a2, a3, a4, a5⟩ := sbs y x2 _ _ _ he
  refine SU_lt_Rs hL k2 k3 (hM s1 y (by omega) (by omega) a4 x2 (Or.inl ⟨a3, x1⟩) (Nt.chain_c hx hLx hγ ht x1 x2 ?_ he)) ey (hI d1 (by omega) a5).1
  rw [x3]; exact ⟨i, hi, hi', hc⟩
end
end ROCF.Single
