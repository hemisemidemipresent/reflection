import ReflectionOCF.Single.Upper.OrderCorrect

/-!
# All relations of `RC T n` are definable over `V_ω`
-/
noncomputable section
open Ordinal Set
namespace ROCF.Single.Ct
open Nt.Tt
open Nt (Tt Dr Dc S3 Sb3 Clo rec3 Is dc_is dc_isO ind2 MeR dc_me me_iff)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {T : Ordinal.{0}} {n : ℕ} {x y a b c d s t : Tt}

/-! ## Structural relations -/
theorem dc_cf : Dc 2 fun v => Cf (v 0) (v 1) := by
  have key := rec3 (P := fun x c _ => Cf x c) (fun S x c _ => (∃ a b, x = cons a b ∧ c = x) ∨ ∃ a b c', x = ps a b c' ∧ (S a c c ∨ c = b ∨ S c' c c)) (fun x _ _ => x.sz) ?_ ?_ ?_
  · exact (key.sb ![0, 1, 1]).cg fun s v => Iff.rfl
  · intro x c _
    dsimp only
    cases x with
    | cons a b => exact ⟨fun h => Or.inl ⟨a, b, rfl, h⟩, fun h => by rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h, _⟩; exacts [h, (by cases h)]⟩
    | ps a b c' => exact ⟨fun h => Or.inr ⟨a, b, c', rfl, h⟩, fun h => by rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, e, h⟩; exacts [(by cases h), (by cases e; exact h)]⟩
    | _ => exact ⟨fun h => h.elim, fun h => by rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h⟩
  · dr []
  · intro S S' x c z h
    refine or_congr Iff.rfl (exists_congr fun a => exists_congr fun b => exists_congr fun c' => and_congr_right fun e => ?_)
    subst e
    have b1 := sb_ps (show Sb3 (ps a b c') c z (ps a b c') from s_1)
    rw [h a c c (by simp only [Nt.Tt.sz]; omega) b1.1 s_2 s_2, h c' c c (by simp only [Nt.Tt.sz]; omega) b1.2.2 s_2 s_2]
theorem dc_rt : Dc 2 fun v => Rt (v 0) (v 1) := by
  have key := rec3 (P := fun x c _ => Rt x c) (fun S x c _ => ∃ a b, x = cons a b ∧ ((a = oo ∧ S b c c) ∨ (a ≠ oo ∧ c = x))) (fun x _ _ => x.sz) ?_ ?_ ?_
  · exact (key.sb ![0, 1, 1]).cg fun s v => Iff.rfl
  · intro x c _
    dsimp only
    cases x with
    | cons a b => exact ⟨fun h => ⟨a, b, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩
    | _ => exact ⟨fun h => h.elim, fun ⟨_, _, h, _⟩ => by cases h⟩
  · dr []
  · intro S S' x c z h
    refine exists_congr fun a => exists_congr fun b => and_congr_right fun e => ?_
    subst e
    have b1 := sb_cons (show Sb3 (cons a b) c z (cons a b) from s_1)
    rw [h b c c (by simp only [Nt.Tt.sz]; omega) b1.2 s_2 s_2]
theorem dc_lx : Dc 2 fun v => v 1 = lxT (v 0) := by
  have key := rec3 (P := fun x y _ => y = lxT x) (fun S x y _ => (∃ a b c, x = ps a b c ∧ ((c = oo ∧ y = a) ∨ (c ≠ oo ∧ S c y y))) ∨ ((¬ ∃ a b c, x = ps a b c) ∧ y = oo)) (fun x _ _ => x.sz) ?_ ?_ ?_
  · exact (key.sb ![0, 1, 1]).cg fun s v => Iff.rfl
  · intro x y _
    dsimp only
    cases x with
    | ps a b c =>
      by_cases h0 : c = oo
      · subst h0
        exact ⟨fun h => Or.inl ⟨a, b, oo, rfl, Or.inl ⟨rfl, h⟩⟩, fun h => by
          rcases h with ⟨_, _, _, e, h⟩ | ⟨h, _⟩
          · cases e; rcases h with h | h; exacts [h.2, absurd rfl h.1]
          · exact absurd ⟨_, _, _, rfl⟩ h⟩
      · rw [lxT_ps h0]
        exact ⟨fun h => Or.inl ⟨a, b, c, rfl, Or.inr ⟨h0, h⟩⟩, fun h => by
          rcases h with ⟨_, _, _, e, h⟩ | ⟨h, _⟩
          · cases e; rcases h with h | h; exacts [absurd h.1 h0, h.2]
          · exact absurd ⟨_, _, _, rfl⟩ h⟩
    | _ => exact ⟨fun h => Or.inr ⟨(fun ⟨_, _, _, h⟩ => by cases h), h⟩, fun h => by
        rcases h with ⟨_, _, _, h, _⟩ | ⟨_, h⟩
        · cases h
        · exact h⟩
  · dr []
  · intro S S' x c z h
    refine or_congr (exists_congr fun a => exists_congr fun b => exists_congr fun c' => and_congr_right fun e => ?_) Iff.rfl
    subst e
    have b1 := sb_ps (show Sb3 (ps a b c') c z (ps a b c') from s_1)
    rw [h c' c c (by simp only [Nt.Tt.sz]; omega) b1.2.2 s_2 s_2]
theorem dc_snI : Dc 3 fun v => SnI (v 0) (v 1) (v 2) := by
  refine rec3 (fun S y e z => (y = oo ∧ e = z ∧ ((∃ a b, z = cons a b) ∨ ∃ a b o, o = oo ∧ z = ps a b o)) ∨ ∃ a b c y', z = ps a b c ∧ y = ps a b y' ∧ c ≠ oo ∧ S y' e c) (fun _ _ z => z.sz) ?_ ?_ ?_
  · intro y e z
    constructor
    · intro h
      cases h with
      | c => exact Or.inl ⟨rfl, rfl, Or.inl ⟨_, _, rfl⟩⟩
      | m => exact Or.inl ⟨rfl, rfl, Or.inr ⟨_, _, _, rfl, rfl⟩⟩
      | s h0 h => exact Or.inr ⟨_, _, _, _, rfl, rfl, h0, h⟩
    · rintro (⟨rfl, rfl, ⟨_, _, rfl⟩ | ⟨_, _, _, rfl, rfl⟩⟩ | ⟨_, _, _, _, rfl, rfl, h0, h⟩)
      exacts [.c, .m, .s h0 h]
  · dr []
  · intro S S' y e z h
    refine or_congr Iff.rfl (exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun y' => and_congr_right fun e1 => and_congr_right fun e2 => and_congr_right fun _ => ?_)
    subst e1; subst e2
    have b1 := sb_ps (show Sb3 (ps a b y') e (ps a b c) (ps a b c) from s_3)
    have b2 := sb_ps (show Sb3 (ps a b y') e (ps a b c) (ps a b y') from s_1)
    exact h y' e c (by simp only [Nt.Tt.sz]; omega) b2.2.2 s_2 b1.2.2
theorem dc_mem : Dc 2 fun v => Mem (v 0) (v 1) := dc_me.cg fun _ v => me_iff
theorem dc_moI : Dc 3 fun v => MoI (v 0) (v 1) (v 2) := by
  have := dc_isO
  exact (show Dc 3 fun v => ((v 2).isO ∧ v 2 ≠ oo ∧ v 0 = oo ∧ v 1 = v 2) ∨ ∃ o, o = oo ∧ v 2 = ps (v 0) (v 1) o by dr [this]).cg fun _ v =>
    or_congr Iff.rfl ⟨fun ⟨_, h, h'⟩ => h ▸ h', fun h => ⟨_, rfl, h⟩⟩
theorem Dr.exN {k : ℕ} {R : ℕ → Lb.Hf → (Fin k → Tt) → Prop} (h : ∀ j, Dr k (R j)) : ∀ m, Dr k fun s v => ∃ j ≤ m, R j s v
  | 0 => (h 0).cg fun s v => ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨j, h, h'⟩ => by obtain rfl := Nat.le_zero.1 h; exact h'⟩
  | m + 1 => ((Dr.exN h m).or (h (m + 1))).cg fun s v => ⟨fun h => h.elim (fun ⟨j, h, h'⟩ => ⟨j, by omega, h'⟩) fun h => ⟨_, le_rfl, h⟩,
      fun ⟨j, h, h'⟩ => (Nat.lt_or_ge j (m + 1)).imp (fun h1 => ⟨j, by omega, h'⟩) fun h1 => by obtain rfl := le_antisymm h h1; exact h'⟩

/-! ## The relations -/
/-- Critical parts. -/
def rKK (T : Ordinal.{0}) (n : ℕ) (t d : Tt) : Prop := Vt T n t ∧ Kn T t d
def rlxT (x y : Tt) : Prop := y = lxT x
section
variable (hL : Large T) (n)
include hL
theorem dc_V : Dc 1 fun v => Vt T n (v 0) := by have := dc_Lg hL n; unfold Vt; dr [this]
theorem dc_Tm : Dc 1 fun v => rTm T n (v 0) := by have := dc_Lg hL n; have h2 := dc_isO; unfold rTm; dr [this, h2]
theorem dc_Nd : Dc 3 fun v => rNd T n (v 0) (v 1) (v 2) := by
  have dL := dc_Lg hL n; have dl := dc_rlt hL n; have dV := dc_V n hL; have dT := dc_Tm n hL
  have key : Dc 3 fun v => Lg T n (v 0) ∧ Lg T n (v 1) ∧ Nd T (val T (v 0)) (v 1) (v 2) := by
    refine rec3 (P := fun θ x d => Lg T n θ ∧ Lg T n x ∧ Nd T (val T θ) x d) (fun S θ x d => Lg T n θ ∧ Lg T n x ∧
      ((∃ a b, x = cons a b ∧ ((a = oo ∧ S θ b d) ∨ (a ≠ oo ∧ (d = x ∨ (¬ rlt T n x θ ∧ (S θ a d ∨ S θ b d)))))) ∨ ∃ a b c, x = ps a b c ∧ (S θ a d ∨ S θ b d ∨ S θ c d))) (fun _ x _ => x.sz) ?_ ?_ ?_
    · intro θ x d
      dsimp only
      refine and_congr_right fun hθ => and_congr_right fun hx => ?_
      cases x with
      | cons a b =>
        have e : ¬ rlt T n (cons a b) θ ↔ val T θ ≤ val T (cons a b) := ⟨fun h => not_lt.1 fun h' => h ⟨hx, hθ, h'⟩, fun h h' => absurd h'.2.2 h.not_lt⟩
        have ea : (Lg T n θ ∧ Lg T n a ∧ Nd T (val T θ) a d) ↔ Nd T (val T θ) a d := ⟨fun h => h.2.2, fun h => ⟨hθ, hx.1, h⟩⟩
        have eb : (Lg T n θ ∧ Lg T n b ∧ Nd T (val T θ) b d) ↔ Nd T (val T θ) b d := ⟨fun h => h.2.2, fun h => ⟨hθ, hx.2.1, h⟩⟩
        constructor
        · exact fun h => Or.inl ⟨a, b, rfl, by rw [e, ea, eb]; exact h⟩
        · rintro (⟨_, _, e', h⟩ | ⟨_, _, _, h, _⟩)
          · cases e'; rw [e, ea, eb] at h; exact h
          · cases h
      | ps a b c =>
        have ea : (Lg T n θ ∧ Lg T n a ∧ Nd T (val T θ) a d) ↔ Nd T (val T θ) a d := ⟨fun h => h.2.2, fun h => ⟨hθ, hx.1, h⟩⟩
        have eb : (Lg T n θ ∧ Lg T n b ∧ Nd T (val T θ) b d) ↔ Nd T (val T θ) b d := ⟨fun h => h.2.2, fun h => ⟨hθ, hx.2.1, h⟩⟩
        have ec : (Lg T n θ ∧ Lg T n c ∧ Nd T (val T θ) c d) ↔ Nd T (val T θ) c d := ⟨fun h => h.2.2, fun h => ⟨hθ, hx.2.2.1, h⟩⟩
        constructor
        · exact fun h => Or.inr ⟨a, b, c, rfl, by rw [ea, eb, ec]; exact h⟩
        · rintro (⟨_, _, h, _⟩ | ⟨_, _, _, e', h⟩)
          · cases h
          · cases e'; rw [ea, eb, ec] at h; exact h
      | _ => exact ⟨fun h => h.elim, fun h => by rcases h with ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases h⟩
    · dr [dL, dl]
    · intro S S' θ x d h
      refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr ?_ ?_))
      · refine exists_congr fun a => exists_congr fun b => and_congr_right fun e => ?_
        subst e
        have b1 := sb_cons (show Sb3 θ (cons a b) d (cons a b) from s_2)
        rw [h θ a d (by simp only [Nt.Tt.sz]; omega) s_1 b1.1 s_3, h θ b d (by simp only [Nt.Tt.sz]; omega) s_1 b1.2 s_3]
      · refine exists_congr fun a => exists_congr fun b => exists_congr fun c => and_congr_right fun e => ?_
        subst e
        have b1 := sb_ps (show Sb3 θ (ps a b c) d (ps a b c) from s_2)
        rw [h θ a d (by simp only [Nt.Tt.sz]; omega) s_1 b1.1 s_3, h θ b d (by simp only [Nt.Tt.sz]; omega) s_1 b1.2.1 s_3, h θ c d (by simp only [Nt.Tt.sz]; omega) s_1 b1.2.2 s_3]
  refine (show Dc 3 fun v => Vt T n (v 0) ∧ rTm T n (v 1) ∧ (Lg T n (v 0) ∧ Lg T n (v 1) ∧ Nd T (val T (v 0)) (v 1) (v 2)) from
    (dV.s1 0).and ((dT.s1 1).and key)).cg fun _ v => ?_
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2.1, h.1.1, h.2.1.1, h.2.2⟩⟩
theorem dc_Cr : Dc 3 fun v => rCr T n (v 0) (v 1) (v 2) := by
  have d1 := dc_Nd n hL; have dl := dc_rlt hL n
  refine (show Dc 3 fun v => rNd T n (v 0) (v 1) (v 2) ∧ rlt T n (v 2) (v 0) by dr [d1, dl]).cg fun _ v => and_congr_right fun h => ?_
  exact ⟨fun h => h.2.2, fun h' => ⟨(nd_V h.2.1.1 h.2.2).1, h.1.1, h'⟩⟩
theorem dc_Sb : Dc 3 fun v => rSb T n (v 0) (v 1) (v 2) := by
  have d1 := dc_Nd n hL; have dl := dc_rlt hL n
  refine (show Dc 3 fun v => rNd T n (v 0) (v 1) (v 2) ∧ ¬ rlt T n (v 2) (v 0) by dr [d1, dl]).cg fun _ v => and_congr_right fun h => ?_
  exact ⟨fun h' => not_lt.1 fun h1 => h' ⟨(nd_V h.2.1.1 h.2.2).1, h.1.1, h1⟩, fun h h' => absurd h'.2.2 h.not_lt⟩
theorem st_iff (x a : Tt) : rst T n x a ↔ Vt T n x ∧ ∃ α β, x = cons α β ∧ Cf α a ∧ ∀ c, Cf α c → ¬ rlt T n a c := by
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · rintro ⟨α, β, rfl, h0, h1, h2⟩; exact ⟨α, β, rfl, h1, fun c hc h' => absurd h'.2.2 (h2 c hc).not_lt⟩
  · rintro ⟨α, β, rfl, h1, h2⟩
    refine ⟨α, β, rfl, fun h => by subst h; exact h1.elim, h1, fun c hc => not_lt.1 fun h' => h2 c hc ⟨(cf_lg h.1.1 h1).1, (cf_lg h.1.1 hc).1, h'⟩⟩
theorem dc_st : Dc 2 fun v => rst T n (v 0) (v 1) := by
  have d1 := dc_V n hL; have dl := dc_rlt hL n; have dc := dc_cf
  exact (show Dc 2 fun v => Vt T n (v 0) ∧ ∃ α β, v 0 = cons α β ∧ Cf α (v 1) ∧ ∀ c, Cf α c → ¬ rlt T n (v 1) c by dr [d1, dl, dc]).cg fun _ v => (st_iff n hL _ _).symm
theorem dc_Hs : Dc 2 fun v => rHs T n (v 0) (v 1) := by
  have d1 := dc_V n hL; have d2 := dc_Tm n hL; have d3 := dc_Sb n hL; have d4 := dc_st n hL; have dl := dc_rlt hL n
  unfold rHs; dr [d1, d2, d3, d4, dl]
theorem dc_Kn : Dc 2 fun v => Vt T n (v 0) ∧ Kn T (v 0) (v 1) := by
  have d1 := dc_Cr n hL
  exact (show Dc 2 fun v => rCr T n (v 0) (v 0) (v 1) by dr [d1]).cg fun _ v => k_iff
theorem dc_Ks : Dc 2 fun v => rKs T n (v 0) (v 1) := by
  have dK : Dc 2 fun v => rKK T n (v 0) (v 1) := dc_Kn n hL
  refine ind2 (fun S t d => rKK T n t d ∨ ∃ e, rKK T n t e ∧ S e d) ?_ ?_ ?_ ?_
  · repeat' first | exact dK.s2 _ _ | exact Dr.S2 _ _ | dr1
  · rintro S S' h t d (h1 | ⟨e, h1, h2⟩)
    exacts [Or.inl h1, Or.inr ⟨e, h1, h _ _ h2⟩]
  · rintro t d (h1 | ⟨e, h1, h2⟩)
    exacts [⟨h1.1, .b h1.2⟩, ⟨h1.1, .s h1.2 h2.2⟩]
  · rintro Ok hOk t d ⟨h, h'⟩
    induction h' with
    | b h1 => exact hOk [] _ _ (by simp) (Or.inl ⟨h, h1⟩)
    | @s t e d h1 _ ih => exact hOk [(e, d)] _ _ (by simpa using ih (nd_V h.1 h1.1)) (Or.inr ⟨e, ⟨h, h1⟩, by simp⟩)
theorem dc_dg : Dc 2 fun v => rdg T n (v 0) (v 1) := by have d1 := dc_V n hL; unfold rdg; dr [d1]
theorem dc_dl : Dc 2 fun v => rdl T n (v 0) (v 1) := by
  have d1 := dc_V n hL
  have d2 : Dc 2 fun v => rlxT (v 0) (v 1) := dc_lx
  refine (show Dc 2 fun v => Vt T n (v 0) ∧ ∃ α β, v 0 = cons α β ∧ rlxT α (v 1) from ?_).cg fun _ v => Iff.rfl
  repeat' first | exact d1.s1 _ | exact d2.s2 _ _ | dr1
theorem dc_Co : Dc 2 fun v => rCo T n (v 0) (v 1) := by have d1 := dc_Lg hL n; have d2 := dc_cf; unfold rCo; dr [d1, d2]
theorem dc_Rt : Dc 2 fun v => rRt T n (v 0) (v 1) := by have d1 := dc_Lg hL n; have d2 := dc_rt; unfold rRt; dr [d1, d2]
theorem dc_Lx : Dc 2 fun v => rLx T n (v 0) (v 1) := ((dc_Lg hL n).s1 0).and dc_lx
theorem dc_Bl : Dc 2 fun v => rBl T n (v 0) (v 1) := by
  have d1 := dc_V n hL; have dl := dc_rlt hL n; have d2 := dc_dl n hL
  refine (show Dc 2 fun v => Vt T n (v 0) ∧ Vt T n (v 1) ∧ rlt T n (v 0) (v 1) ∧ ∃ ξ' ξ, rdl T n (v 0) ξ' ∧ rdl T n (v 1) ξ ∧ rlt T n ξ' ξ by dr [d1, dl, d2]).cg fun _ v => ?_
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1.2.2, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, ⟨h.1.1, h.2.1.1, h.2.2.1⟩, h.2.2.2⟩⟩
theorem tri_iff {u s : Tt} (hu : Vt T n u) (hs : Vt T n s) : TriV T u s ↔ (∃ δ, rCr T n u u δ ∧ ¬ rlt T n δ s) ∨
    ∀ a b, rst T n u a → rst T n s b → rlt T n b a ∨ (b = a ∧ ∃ αs βs αu βu, s = cons αs βs ∧ u = cons αu βu ∧ rlt T n αs αu) := by
  refine or_congr (exists_congr fun δ => ?_) (forall_congr' fun a => forall_congr' fun b => ?_)
  · constructor
    · exact fun ⟨h1, h2⟩ => ⟨k_iff.2 ⟨hu, h1⟩, fun h => absurd h.2.2 h2.not_lt⟩
    · exact fun ⟨h1, h2⟩ => ⟨(k_iff.1 h1).2, not_lt.1 fun h => h2 ⟨(nd_V hu.1 (k_iff.1 h1).2.1).1, hs.1, h⟩⟩
  · constructor
    · rintro h ⟨_, h1⟩ ⟨_, h2⟩
      have la : Lg T n a := by obtain ⟨α, β, rfl, _, h3, _⟩ := h1; exact (cf_lg hu.1.1 h3).1
      have lb : Lg T n b := by obtain ⟨α, β, rfl, _, h3, _⟩ := h2; exact (cf_lg hs.1.1 h3).1
      rcases h h1 h2 with h5 | ⟨h5, αs, βs, αu, βu, rfl, rfl, h3⟩
      exacts [Or.inl ⟨lb, la, h5⟩, Or.inr ⟨h5, _, _, _, _, rfl, rfl, hs.1.1, hu.1.1, h3⟩]
    · intro h h1 h2
      rcases h ⟨hu, h1⟩ ⟨hs, h2⟩ with h | ⟨h, αs, βs, αu, βu, e, e', h3⟩
      exacts [Or.inl h.2.2, Or.inr ⟨h, _, _, _, _, e, e', h3.2.2⟩]
theorem dc_Bt : Dc 2 fun v => rBt T n (v 0) (v 1) := by
  have d1 := dc_V n hL; have dl := dc_rlt hL n; have d2 := dc_Cr n hL; have d3 := dc_st n hL
  refine (show Dc 2 fun v => Vt T n (v 0) ∧ Vt T n (v 1) ∧ rlt T n (v 1) (v 0) ∧ ∀ u, Vt T n u → rlt T n (v 1) u → ¬ rlt T n (v 0) u → (∃ δ, rCr T n u u δ ∧ ¬ rlt T n δ (v 1)) ∨
    ∀ a b, rst T n u a → rst T n (v 1) b → rlt T n b a ∨ (b = a ∧ ∃ αs βs αu βu, v 1 = cons αs βs ∧ u = cons αu βu ∧ rlt T n αs αu) by dr [d1, dl, d2, d3]).cg fun _ v => ?_
  refine and_congr_right fun ht => and_congr_right fun hs => and_congr ⟨fun h => h.2.2, fun h => ⟨hs.1, ht.1, h⟩⟩ (forall_congr' fun u => forall_congr' fun hu => ?_)
  rw [← tri_iff n hL hu hs]
  exact ⟨fun h h1 h2 => h ⟨hs.1, hu.1, h1⟩ fun h => absurd h.2.2 h2.not_lt, fun h h1 h2 => h h1.2.2 (not_lt.1 fun h' => h2 ⟨ht.1, hu.1, h'⟩)⟩
theorem dc_Bd (k : ℕ) : Dc 1 fun v => rBd T n k (v 0) := by
  have d1 := dc_Lg hL n; have d2 := dc_hb k
  exact (show Dc 1 fun v => Lg T n (v 0) ∧ hb k (v 0) by dr [d1, d2]).cg fun _ v => and_congr_right fun h => (hb_iff hL k h).symm
theorem dc_Id (j : ℕ) : Dc 3 fun v => rId T n j (v 0) (v 1) (v 2) := by
  have d1 := dc_Tm n hL; have d2 := dc_Bd n hL (n + 1 - j); have d3 := dc_is (jn j)
  exact (show Dc 3 fun v => (∃ u, Is (jn j) u ∧ v 0 = ps u (v 1) (v 2)) ∧ rTm T n (v 2) ∧ rBd T n (n + 1 - j) (v 1) by dr [d1, d2, d3]).cg fun _ v =>
    and_congr ⟨fun ⟨_, h, h'⟩ => by rw [show _ = _ from h] at h'; exact h', fun h => ⟨_, rfl, h⟩⟩ Iff.rfl
theorem dc_Lv (j : ℕ) : Dc 1 fun v => rLv T n j (v 0) := by have := dc_Id n hL j; unfold rLv; dr [this]
theorem dc_ll : Dc 2 fun v => rll T n (v 0) (v 1) := by
  refine (Dr.exN (R := fun j' _ v => ∃ j ≤ j', j < j' ∧ rLv T n j (v 0) ∧ rLv T n j' (v 1)) (fun j' => Dr.exN (fun j => ?_) j') n).cg fun _ v => ?_
  · exact (Dr.ct (j < j')).and (((dc_Lv n hL j).s1 0).and ((dc_Lv n hL j').s1 1))
  · exact exists_congr fun j' => and_congr_right fun _ => exists_congr fun j => ⟨fun ⟨_, h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h.le, h, h'⟩⟩
theorem dc_Ky : Dc 2 fun v => rKy T n (v 0) (v 1) := by
  have d1 := dc_mem
  refine Dr.and ?_ (Dr.exN (fun j => (dc_Lv n hL j).s1 1) n)
  dr [d1]
omit hL in
theorem dc_Cf : Dc 2 fun v => rCf (v 0) (v 1) := by have d1 := dc_mem; unfold rCf; dr [d1]
omit hL in
theorem dc_Tg : Dc 2 fun v => rTg (v 0) (v 1) := by unfold rTg; dr []
theorem dc_cF : ∀ m j, Dc 3 fun v => cF T n m j (v 0) (v 1) (v 2)
  | 0, j => Dr.fa
  | m + 1, j => by
    have h1 := dc_cF m (j + 1); have h2 := dc_Id n hL j; have h3 := dc_Lx n hL
    unfold cF
    refine Dr.and (by dr []) (Dr.or (h2.s3 0 1 2) (Dr.and (Dr.ct _) ?_))
    dr [h1, h3]
theorem dc_Ci (j : ℕ) : Dc 3 fun v => rCi T n j (v 0) (v 1) (v 2) := dc_cF n hL _ _
theorem dc_Lw : Dc 2 fun v => rLw T n (v 0) (v 1) := by
  refine Dr.exN (fun j => ?_) n
  have d1 := dc_Id n hL j; have d2 := dc_Tg; have d3 := dc_rlt hL n; have d4 := dc_Co n hL; have d5 := dc_Cf; have d6 := dc_Ky n hL; have d7 := dc_ll n hL; have d8 := dc_Ci n hL j
  unfold lwB
  dr [d1, d2, d3, d4, d5, d6, d7, d8]
theorem dc_Sn : Dc 3 fun v => rSn T n (v 0) (v 1) (v 2) := ((dc_Lg hL n).s1 2).and dc_snI
theorem dc_Mo : Dc 3 fun v => rMo T n (v 0) (v 1) (v 2) := ((dc_Lg hL n).s1 2).and dc_moI
end
end ROCF.Single.Ct
