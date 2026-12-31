import ReflectionOCF.Single.Upper.Tables
import ReflectionOCF.Single.Upper.ExprInduction

/-!
# Reflection in the universe

`refl0`: one use of `Π_N`-reflection. `all_rv`: the universe reflects on all indices `(j, ξ, b)` for which the coefficients of `ξ` are `≤ b` and built from `W`, provided that induction holds along such coefficients.
`CX B c`: `c` is built from `W^B`. `Ac Q b`: `b` is in the accessible part of `{y | CX Q y}`.
-/
namespace ROCF.Sw
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

section
variable {M : Type} {E : M → M → Prop} {T : M} {R : Rl M} {n : ℕ}
/-- `RS` for the universe. -/
def RV (E : M → M → Prop) (T : M) (R : Rl M) (n : ℕ) (k : M) : Prop := ∀ j, j < n + 1 → R.Lv j k → RB E T R j (fun _ => True) k
theorem DR.dRV (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f : Γ → M} (hf : Vr f) : Dq E false fun γ => RV E T R n (f γ) := by
  refine LV.dq (k := n + 4) (b := true) (R := fun B γ => ∀ j, j < n + 1 → R.Lv j (f γ) → RB E T R j B (f γ)) ?_
  refine LV.allLt (n + 1) (R := fun j B γ => R.Lv j (f γ) → RB E T R j B (f γ)) fun j hj => ?_
  exact LV.imp (LV.base (R := fun γ => R.Lv j (f γ)) (D.eLv j hf)) (LV.upto (by omega) (D.lRB j hf))
theorem DR.dRS (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E false fun γ => RS E T R (f γ) (g γ) := by
  refine Dq.a2 (R := RS E T R) ?_ hf hg; unfold RS
  exact Dq.ex (Dq.ex (Dq.any (Dq.and (D.dTab (by vz) (by vz)) (Dq.and (by dz []) (dinw (by vz) (by vz) (by vz))))))
theorem DR.dVd (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E false fun γ => Vd E T R (IB E T R fun x => E x (f γ)) (g γ) := by
  refine Dq.a2 (R := fun P t => Vd E T R (IB E T R fun x => E x P) t) ?_ hf hg; unfold Vd
  refine Dq.ex (Dq.and (Dq.any (D.est (by vz) (by vz))) (Dq.ex (Dq.ex (Dq.and (Dq.all ?_) (Dq.any (D.dWr (by vz) (by vz) (by vz)))))))
  refine Dq.any (Dq.iff (by dz []) (Dq.and (by dz []) ?_))
  exact D.dCc (U := fun a => IB E T R fun x => E x a) D.uIB (by vz) (by vz) (by vz)

/-- `b` is in the accessible part of `{y | CX Q y}`. -/
def Ac (E : M → M → Prop) (T : M) (R : Rl M) (Q b : M) : Prop := ∃ S g, (∀ y, E y S ↔ E y T ∧ CX E T R (fun x => E x Q) y) ∧ Wr E R S g b
theorem DR.dAc (D : DR E R) [Nonempty M] {Γ : Type} [Ctx M Γ] {f g : Γ → M} (hf : Vr f) (hg : Vr g) : Dq E false fun γ => Ac E T R (f γ) (g γ) := by
  refine Dq.a2 (R := Ac E T R) ?_ hf hg; unfold Ac; dz [D.dCX, D.dWr]
/-- Values `≤ b` that are built from `W^B`. -/
def AQ (E : M → M → Prop) (T : M) (R : Rl M) (B : M → Prop) (b c : M) : Prop := leR R c b ∧ CX E T R B c
theorem CX.mono {B B' : M → Prop} (h : ∀ x, B x → B' x) {c : M} : CX E T R B c → CX E T R B' c := fun ⟨θ, h1, h2, Y, h3, k, h4, h5⟩ => ⟨θ, h1, h2, Y, h Y h3, k, h k h4, h5⟩
theorem CX.tr {B : M → Prop} {c c' : M} (h1 : ∀ θ, R.Hs θ c' → R.Hs θ c) (h2 : ∀ θ d, R.Cr θ c d → R.Cr θ c' d) : CX E T R B c' → CX E T R B c := fun ⟨θ, h3, h4, Y, h5, k, h6, h7, h8⟩ =>
  ⟨θ, h3, h1 θ h4, Y, h5, k, h6, h7, fun d dT hd => h8 d dT (h2 θ d hd)⟩

variable (H : ModelKPRef E 3) (D : DR E R) (F : Fc E T R n)
include H D F
omit D F in
theorem dAQ (D : DR E R) (Q b : M) : Dq E false fun q : Unit × M => AQ E T R (fun x => E x Q) b q.2 := by
  haveI := H.nonempty
  unfold AQ; dz [D.ele, D.dCX]
omit D F in
theorem dCXV (D : DR E R) : Dq E false fun q : Unit × M => CX E T R (fun _ => True) q.2 := by
  haveI := H.nonempty
  refine LV.dq (k := 1) (b := false) (R := fun B (q : Unit × M) => CX E T R B q.2) ?_
  unfold CX
  refine LV.tex (R := fun B (q : Unit × M) θ => R.Hs θ q.2 ∧ CB E T R B θ q.2) ?_
  exact LV.and (LV.base (R := fun q : (Unit × M) × M => R.Hs q.2 q.1.2) (D.eHs (by vz) (by vz))) (D.lCB (by vz) (by vz))
omit D F in
theorem dAV (D : DR E R) (b : M) : Dq E false fun q : Unit × M => AQ E T R (fun _ => True) b q.2 := by
  haveI := H.nonempty
  exact Dq.and (Dq.any (D.ele (by vz) (by vz))) (dCXV H D)
theorem cx_iff {B : M → Prop} (h0 : NE E T R B) {c : M} : CX E T R B c ↔ ∃ θ, R.Hs θ c ∧ ∀ d, R.Cr θ c d → IB E T R B d :=
  ⟨fun ⟨θ, _, h1, h2⟩ => ⟨θ, h1, (cb_iff H D F h0).1 h2⟩, fun ⟨θ, h1, h2⟩ => ⟨θ, F.ObT (F.hsT h1).1, h1, (cb_iff H D F h0).2 h2⟩⟩
theorem cx_z0 {B : M → Prop} (h0 : NE E T R B) : CX E T R B R.z0 := let ⟨θ, hθ⟩ := F.hsZ; (cx_iff H D F h0).2 ⟨θ, hθ, fun d hd => absurd hd F.crZ⟩
theorem cc_cx {B : M → Prop} (h0 : NE E T R B) {t c : M} (hW : ∀ d, IB E T R B d → R.lt d t) : Cc E T R (IB E T R B) t c ↔ CX E T R B c := by
  rw [cx_iff H D F h0]
  exact ⟨fun ⟨θ, _, h1, h2⟩ => ⟨θ, h1, fun d hd => (h2 d (F.vT (F.crV hd).1) hd).1⟩, fun ⟨θ, h1, h2⟩ => ⟨θ, F.ObT (F.hsT h1).1, h1, fun d _ hd => ⟨h2 d hd, hW d (h2 d hd)⟩⟩⟩
/-- Coefficients of the first argument. -/
theorem co_cx {B : M → Prop} (h0 : NE E T R B) {v α a c : M} (hK : KS E T R (IB E T R B) v) (h1 : R.dg v α) (h2 : R.st v a) (h3 : R.Co α c) : leR R c a ∧ CX E T R B c :=
  let ⟨g1, g2, g3⟩ := F.coD h1 h3 h2
  ⟨g1, (cx_iff H D F h0).2 ⟨v, g2, fun d hd => hK d (F.vT (F.crV hd).1) (g3 d hd)⟩⟩
theorem st_cx {B : M → Prop} (h0 : NE E T R B) {v a : M} (hK : KS E T R (IB E T R B) v) (h2 : R.st v a) : CX E T R B a :=
  let ⟨g1, g2⟩ := F.coA h2
  (cx_iff H D F h0).2 ⟨v, g1, fun d hd => hK d (F.vT (F.crV hd).1) (g2 d hd)⟩
theorem ac_ti {Q b : M} (h : Ac E T R Q b) : TIs E R (AQ E T R (fun x => E x Q) b) := by
  haveI := H.nonempty
  obtain ⟨S, g, hS, hg⟩ := h
  have hAS : ∀ {y}, CX E T R (fun x => E x Q) y → E y S := fun {y} hy => (hS y).2 ⟨let ⟨_, _, h, _⟩ := hy; F.ObT (F.tmO (F.hsT h).2), hy⟩
  intro P hP hp
  have key : ∀ z, AQ E T R (fun x => E x Q) b z → leR R z b → P z := by
    refine wr_ti H hg.1 (P := fun y => ∀ z, AQ E T R (fun x => E x Q) b z → leR R z y → P z) ?_ (fun y hy ih z hz hzy => ?_) hg
    · exact Dq.all (R := fun (q : Unit × M) z => AQ E T R (fun x => E x Q) b z → leR R z q.2 → P z) (Dq.imp (Dq.a1 (dAQ H D Q b) (by vz)) (Dq.imp (Dq.any (D.ele (by vz) (by vz))) (Dq.a1 hP (by vz))))
    · exact hp z hz fun w hw hlt => ih w (hAS hw.2) (lt_le F hlt hzy) w hw (Or.inl rfl)
  exact fun x hx => key x hx hx.1
theorem ti_ac {B : M → Prop} {Q b : M} (h : TIs E R (AQ E T R B b)) (hB : ∀ c, CX E T R (fun x => E x Q) c → CX E T R B c) (hb : CX E T R (fun x => E x Q) b) : Ac E T R Q b := by
  haveI := H.nonempty
  obtain ⟨S, hS⟩ := sep_dq H (R := fun (_ : Unit) y => CX E T R (fun x => E x Q) y) (by dz [D.dCX]) () T
  have bT : E b T := let ⟨_, _, h, _⟩ := hb; F.ObT (F.tmO (F.hsT h).2)
  obtain ⟨g, hg⟩ := h (fun c => E c S → ∃ g, Wr E R S g c) (by dz [D.dWr]) (fun c hc ih hcS => wr_step H D hcS fun z hz hlt =>
    ih z ⟨Or.inr (lt_le F hlt hc.1), hB z ((hS z).1 hz).2⟩ hlt hz) b ⟨Or.inl rfl, hB b hb⟩ ((hS b).2 ⟨bT, hb⟩)
  exact ⟨S, g, hS, hg⟩
theorem vd_ac {Q t : M} (h0 : NE E T R fun x => E x Q) (hW : ∀ d, IB E T R (fun x => E x Q) d → R.lt d t) : Vd E T R (IB E T R fun x => E x Q) t ↔ ∃ a, R.st t a ∧ Ac E T R Q a := by
  unfold Vd Ac
  simp only [cc_cx H D F h0 hW]
theorem taV : TaB E T R fun _ => True := fun P _ => let ⟨A, w, h1, h2⟩ := tab_ex H D F P; ⟨A, trivial, w, trivial, h1, h2⟩
theorem rvI {k : M} (h : ∀ ν, E ν T → R.Lw ν k → Lg E T R (fun _ => True) ν → (∀ i, E i T → R.Ky ν i → R.ll i k → RV E T R n i) → ∀ ρ, E ρ T → GG E T R (fun _ => True) ρ →
    ∃ P, Good E T R P ∧ (∀ i, E i T → R.Ky ν i → RS E T R P i) ∧ Lg E T R (fun x => E x P) ν ∧ GG E T R (fun x => E x P) ρ) : RV E T R n k := by
  intro j hj hk
  rw [rb_iff H D F]
  intro ν νT hν hL hlow ρ ρT hρ
  obtain ⟨P, h1, h2, h3⟩ := h ν νT hν hL (fun i iT hi hl j' hj' hi' => by
    obtain ⟨j'', h1, h2⟩ := F.lv2 hj hk hl
    obtain rfl := F.lv3 hj' (by omega) hi' h2
    exact hlow i iT hi hl j' h1 hi') ρ ρT hρ
  obtain ⟨A, w, h4, h5⟩ := tab_ex H D F P
  refine ⟨P, trivial, A, trivial, w, trivial, h4, h5, h1, fun i iT hi => ?_, h3⟩
  obtain ⟨A', w', h6, h7, h8⟩ := h2 i iT hi
  exact (tab_uniq H D F h6 h4 P h7 h5 i iT).1 h8
omit H D in
/-- Indices of level `≥ j` are not below an index of level `j`. -/
theorem ci_ll {j : ℕ} {i k ζ b : M} (hj : j ≤ n) (h : R.Ci j i ζ b) (hk : R.Lv j k) (hl : R.ll i k) : False := by
  obtain ⟨j', h1, h2, ξ', h3, _⟩ := F.ciT hj h
  obtain ⟨j'', h4, h5⟩ := F.lv2 (by omega) hk hl
  have := F.lv3 h1 (by omega) (F.idT (by omega) h3).2.2.2.2 h5
  omega
omit H D in
theorem ll_tr {j j' : ℕ} {i k k' : M} (hj : j ≤ n) (hj' : j' ≤ n) (hle : j ≤ j') (hk : R.Lv j k) (hk' : R.Lv j' k') (hl : R.ll i k) : R.ll i k' := by
  obtain ⟨j'', h4, h5⟩ := F.lv2 (by omega) hk hl
  exact (F.llL (by omega) hj' h5 hk').2 (by omega)
omit H D in
theorem bd_up {k m : ℕ} {x : M} (h : R.Bd k x) (hk : k ≤ m) (hm : m ≤ n) : R.Bd m x := by
  induction hk with
  | refl => exact h
  | step _ ih => exact F.BdU (by omega) (ih (by omega))
section
variable (HN : ModelKPRef E (n + 3))
include HN
/-- **`Π_N`-reflection.** -/
theorem refl0 {ν ρ : M} (νT : E ν T) (hν : Lg E T R (fun _ => True) ν) (hR : ∀ i, E i T → R.Ky ν i → RV E T R n i) (hρ : GG E T R (fun _ => True) ρ) :
    ∃ Q, Good E T R Q ∧ (∀ i, E i T → R.Ky ν i → RS E T R Q i) ∧ Lg E T R (fun x => E x Q) ν ∧ GG E T R (fun x => E x Q) ρ := by
  haveI := H.nonempty
  obtain ⟨Q, _, htr, hq, h1, h2, h3, h4, h5, h6⟩ := refl_lv HN (γ := ())
    (LV.and (LV.upto (by omega) D.lExB) (LV.and (LV.upto (by omega) D.lDaB) (LV.and (LV.upto (by omega) D.lTaB)
      (LV.and (LV.upto (by omega) (D.lLg (f := fun _ => ν) (by vz))) (LV.and (LV.upto (by omega) (D.lGG (f := fun _ => ρ) (by vz)))
        (LV.tall (k := n + 2) (R := fun B (_ : Unit) i => R.Ky ν i → ∀ j, j < n + 1 → R.Lv j i → RB E T R j B i)
          (LV.imp (LV.base (R := fun q : Unit × M => R.Ky ν q.2) (D.eKy (by vz) (by vz))) (LV.allLt (n + 1) (R := fun j B (q : Unit × M) => R.Lv j q.2 → RB E T R j B q.2) fun j hj =>
            LV.imp (LV.base (R := fun q : Unit × M => R.Lv j q.2) (D.eLv j (by vz))) (LV.upto (by omega) (D.lRB j (by vz)))))))))))
    ⟨exV H D F, daV H D, taV H D F, hν, hρ, hR⟩ ![T]
  have hT : E T Q := hq 0
  refine ⟨Q, ⟨hT, htr, h1, h2⟩, fun i iT hi => ?_, h4, h5⟩
  obtain ⟨j, hj, hij⟩ := F.lvK hi
  exact (rb_rs H D F h3 j hj i iT hij).1 (h6 i iT hi j hj hij)
/-- The universe reflects on all indices with coefficients along which induction holds. -/
theorem all_rv {b : M} (hTI : TIs E R (AQ E T R (fun _ => True) b)) : ∀ m j, j + m = n → 1 ≤ j → ∀ ξ, Ex R (AQ E T R (fun _ => True) b) n ξ → ∀ k, R.Id j k ξ b → RV E T R n k := by
  haveI := H.nonempty
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro j hjm h1
  have hj : j ≤ n := by omega
  refine ti_ex H D F (dAV H D b) hTI n le_rfl (fun ξ => ∀ k, R.Id j k ξ b → RV E T R n k) ?_ fun ξ hξ ih k hk => ?_
  · exact Dq.all (R := fun (q : Unit × M) k => R.Id j k q.2 b → RV E T R n k) (Dq.imp (Dq.any (D.eId j (by vz) (by vz) (by vz))) (D.dRV (by vz)))
  refine rvI H D F fun ν νT hν hLν hlow ρ ρT hρ => refl0 H D F HN νT hLν (fun i iT hi => ?_) hρ
  obtain ⟨ζ, _, h2, h3, h4⟩ := F.lwD hj hk hν
  rcases h4 i hi with h5 | h5
  · exact hlow i iT hi h5
  obtain ⟨j', h6, h7, ξ', h8, h9, h10⟩ := F.ciT hj h5
  have hx : Ex R (AQ E T R (fun _ => True) b) n ξ' := by
    obtain ⟨_, g1, _, g2, _⟩ := F.idT (by omega) h8
    refine ⟨g1, bd_up F g2 (by omega) le_rfl, fun c hc => ?_⟩
    obtain ⟨g3, g4⟩ := h3 c (h10 c hc)
    exact ⟨g3, hLν c (F.cfT g4) g4⟩
  rcases Nat.lt_or_ge j j' with h | h
  · exact IH (n - j') (by omega) j' (by omega) (by omega) ξ' hx i h8
  · obtain rfl : j = j' := by omega
    exact ih ξ' hx (h9.lt F h2) i h8
end
end
end ROCF.Sw
