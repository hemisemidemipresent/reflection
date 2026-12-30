import ReflectionOCF.LowerBound.WellOrdering.FactsInModels2

/-!
# Least elements inside models, for relations given by formulas
-/
namespace ROCF.Ln
open Lb (im1 im2 im3 I1 I2 I3 I2l I2r In Un un_lst rl)
open Fml
set_option linter.unusedVariables false
section
variable {M : Type} {E : M → M → Prop} [Nonempty M] {a : M}
theorem fq1 (φ : Fml 1) : Dq E true fun q : Unit × M => im1 Subtype.val (fun x : In E a => Sat (inner E a) φ ![x]) q.2 := by
  refine (rl φ (a := a) (Γ := Unit × M) ![fun q => q.2] (by intro i; fin_cases i; exact Ctx.Vr.z)).cg fun q => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨q.2, h1 0⟩, rfl, (iff_of_eq (congrArg _ ?_)).1 h2⟩
    funext i; fin_cases i; rfl
  · rintro ⟨x, hx, h2⟩
    obtain ⟨⟨⟩, x'⟩ := q
    obtain rfl : x' = x.1 := hx
    refine ⟨by intro i; fin_cases i; exact x.2, (iff_of_eq (congrArg _ ?_)).1 h2⟩
    funext i; fin_cases i; rfl
theorem fq2 (φ : Fml 2) : Dq E true fun q : (Unit × M) × M => im2 Subtype.val (fun x y : In E a => Sat (inner E a) φ ![x, y]) q.1.2 q.2 := by
  refine (rl φ (a := a) (Γ := (Unit × M) × M) ![fun q => q.1.2, fun q => q.2] (by intro i; fin_cases i; exacts [Ctx.Vr.z.s, Ctx.Vr.z])).cg fun q => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨q.1.2, h1 0⟩, ⟨q.2, h1 1⟩, rfl, rfl, (iff_of_eq (congrArg _ ?_)).1 h2⟩
    funext i; fin_cases i <;> rfl
  · rintro ⟨x, y, hx, hy, h2⟩
    obtain ⟨⟨⟨⟩, x'⟩, y'⟩ := q
    obtain rfl : x' = x.1 := hx
    obtain rfl : y' = y.1 := hy
    refine ⟨by intro i; fin_cases i; exacts [x.2, y.2], (iff_of_eq (congrArg _ ?_)).1 h2⟩
    funext i; fin_cases i <;> rfl
theorem fq3 (φ : Fml 3) : Dq E true fun q : ((Unit × M) × M) × M => im3 Subtype.val (fun x y z : In E a => Sat (inner E a) φ ![x, y, z]) q.1.1.2 q.1.2 q.2 := by
  refine (rl φ (a := a) (Γ := ((Unit × M) × M) × M) ![fun q => q.1.1.2, fun q => q.1.2, fun q => q.2] (by intro i; fin_cases i; exacts [Ctx.Vr.z.s.s, Ctx.Vr.z.s, Ctx.Vr.z])).cg fun q => ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨q.1.1.2, h1 0⟩, ⟨q.1.2, h1 1⟩, ⟨q.2, h1 2⟩, rfl, rfl, rfl, (iff_of_eq (congrArg _ ?_)).1 h2⟩
    funext i; fin_cases i <;> rfl
  · rintro ⟨x, y, z, hx, hy, hz, h2⟩
    obtain ⟨⟨⟨⟨⟩, x'⟩, y'⟩, z'⟩ := q
    obtain rfl : x' = x.1 := hx
    obtain rfl : y' = y.1 := hy
    obtain rfl : z' = z.1 := hz
    refine ⟨by intro i; fin_cases i; exacts [x.2, y.2, z.2], (iff_of_eq (congrArg _ ?_)).1 h2⟩
    funext i; fin_cases i <;> rfl
variable (F : Fms) (n : ℕ)
/-- The relations in the model. -/
def Fms.RM (a1 b1 : In E a) : Rl M := imR Subtype.val (F.RR n (inner E a) a1 b1)
theorem dr_RM (a1 b1 : In E a) : DR E (F.RM n a1 b1) where
  V := fq1 _
  Nx := fq1 _
  lt := fq2 _
  Bt := fq2 _
  Bl := fq2 _
  dg := fq2 _
  Cm := fq2 _
  ar := fq2 _
  Sc := fq2 _
  st := fq2 _
  LE := fq2 _
  ix := fq2 _
  Hs := fq2 _
  Ky := fq2 _
  Cf := fq2 _
  Lw := fq2 _
  ll := fq2 _
  Tp := fq2 _
  Cr := fq3 _
  Sn := fq3 _
  Sb := fq3 _
  Up := fq3 _
  Bd k := by
    by_cases h : k ≤ n
    · refine (fq1 (a := a) (F.Bd k)).cg fun q => ?_
      exact ⟨fun ⟨x, hx, h1⟩ => ⟨x, hx, h, h1⟩, fun ⟨x, hx, _, h1⟩ => ⟨x, hx, h1⟩⟩
    · refine ((fq1 (a := a) (F.Bd k)).and (fq1 (a := a) (F.Bd k)).not).cg fun q => ?_
      exact ⟨fun h1 => absurd h1.1 h1.2, fun ⟨x, _, h1, _⟩ => absurd h1 h⟩
  Lv k := fq1 _
end
theorem least_F {M : Type} {E : M → M → Prop} {L : ℕ} (H : ModelKPRef E (L + 2)) (hL : 1 ≤ L) (F : Fms) (n : ℕ) {a : M} {a1 b1 : In E a}
    (F1 : Fl (F.TT (inner E a)) (F.RR n (inner E a) a1 b1) L n) (W : F.Wu n (inner E a) a1 b1) (lo : Fml 2)
    (hlo : ∀ x y : In E a, Sat (inner E a) lo ![x, y] → F.TT (inner E a) y ∧ (F.RR n (inner E a) a1 b1).lt x y ∧ (F.RR n (inner E a) a1 b1).Bd n x ∧ (F.RR n (inner E a) a1 b1).Bd n y)
    (s : M) (hs : ∃ y, E y s) (hsa : ∀ y, E y s → E y a) : ∃ m : In E a, E m.1 s ∧ ∀ y : In E a, E y.1 s → ¬ Sat (inner E a) lo ![y, m] := by
  haveI := H.nonempty
  have H3 : ModelKPRef E 3 := H.mono (by omega)
  have inj : Function.Injective (Subtype.val : In E a → M) := Subtype.val_injective
  have D := dr_RM (E := E) F n a1 b1
  -- the set of terms
  obtain ⟨T, hT⟩ := sep_dq H3 (R := fun (_ : Unit) x => im1 Subtype.val (F.TT (inner E a)) x) (fq1 F.T) () a
  have hT' : (fun x => E x T) = im1 Subtype.val (F.TT (inner E a)) :=
    funext fun x => propext ((hT x).trans ⟨fun h => h.2, fun h => ⟨by obtain ⟨y, rfl, _⟩ := h; exact y.2, h⟩⟩)
  have hTT : ∀ {x : In E a}, E x.1 T ↔ F.TT (inner E a) x := fun {x} => (iff_of_eq (congrFun hT' x.1)).trans (I1 inj)
  have F2 : Fl (fun x => E x T) (F.RM n a1 b1) L n := by rw [hT']; exact F1.im inj
  have FF : Fc E T (F.RM n a1 b1) L n := by
    refine F2.fc (fun k x hx => by obtain ⟨_, _, h, _⟩ := hx; exact h) fun P hP h => ?_
    let G : M → M → Prop := im2 Subtype.val (F.GG (inner E a))
    have dG : Dq E true fun q : (Unit × M) × M => G q.1.2 q.2 := fq2 F.G
    have key : ∀ m, (∀ hm : E m a, ∀ x : In E a, F.TT (inner E a) x → F.GG (inner E a) x ⟨m, hm⟩ → P x.1) ∧
        ∀ u, E u m → ∀ hu : E u a, ∀ x : In E a, F.TT (inner E a) x → F.GG (inner E a) x ⟨u, hu⟩ → P x.1 := by
      have hQ : ∀ m, (∀ x, E x T → G x m → P x) ↔ ∀ hm : E m a, ∀ x : In E a, F.TT (inner E a) x → F.GG (inner E a) x ⟨m, hm⟩ → P x.1 := by
        intro m
        constructor
        · exact fun h hm x hx hG => h x.1 (hTT.2 hx) ⟨x, ⟨m, hm⟩, rfl, rfl, hG⟩
        · rintro h _ hx ⟨x, m, rfl, rfl, hG⟩; exact h m.2 x (hTT.1 hx) hG
      simp only [← hQ]
      intro m
      refine ind_dq H3 (P := fun m => (∀ x, E x T → G x m → P x) ∧ ∀ u, E u m → ∀ x, E x T → G x u → P x) ?_ (fun m ih => ⟨?_, fun u hu => (ih u hu).1⟩) m
      · have dP : ∀ {Γ : Type} [Ctx M Γ] {f : Γ → M}, Vr f → Dq E false fun γ => P (f γ) := fun hf => Dq.a1 hP hf
        have dG' : ∀ {Γ : Type} [Ctx M Γ] {f g : Γ → M}, Vr f → Vr g → Dq E false fun γ => G (f γ) (g γ) := fun hf hg => (Dq.a2 dG hf hg).any
        refine Dq.and (Dq.ball (Ctx.c _) (Dq.imp (dG' (by vr) (by vr)) (dP (by vr)))) (Dq.ball (by vr) (Dq.ball (Ctx.c _) (Dq.imp (dG' (by vr) (by vr)) (dP (by vr)))))
      · rintro _ hx ⟨x, m, rfl, rfl, hG⟩
        refine h x.1 hx fun y hy hS => ?_
        obtain ⟨y, x', rfl, e, hS⟩ := hS
        obtain rfl := inj e
        obtain ⟨k, u, h1, h2, h3⟩ := W.2 y x hS m hG
        exact (ih u.1 h2).2 k.1 h1 y.1 hy ⟨y, k, rfl, rfl, h3⟩
    intro x hx
    obtain ⟨x, rfl, hx'⟩ := (iff_of_eq (congrFun hT' x)).1 hx
    obtain ⟨m, hm⟩ := W.1 x hx'
    exact (key m.1).1 m.2 x hx' hm
  obtain ⟨s', hs'⟩ := sep_dq H3 (R := fun (_ : Unit) x => im1 Subtype.val (F.TT (inner E a)) x ∧ (F.RM n a1 b1).Bd n x) ((fq1 F.T).and (D.Bd n)) () s
  have ms : ∀ {x : In E a}, E x.1 s' ↔ E x.1 s ∧ F.TT (inner E a) x ∧ (F.RR n (inner E a) a1 b1).Bd n x := fun {x} => (hs' _).trans (and_congr_right fun _ => and_congr (I1 inj) (I1 inj))
  by_cases h0 : ∃ y, E y s'
  · obtain ⟨m, hm, h1⟩ := least H3 D FF hL H h0 (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := (hs' y).1 hy
      exact ⟨by rw [show E y T ↔ _ from iff_of_eq (congrFun hT' y)]; exact h2, h3⟩)
    have hm' := (hs' m).1 hm
    refine ⟨⟨m, hsa m hm'.1⟩, hm'.1, fun y hy h2 => ?_⟩
    obtain ⟨h3, h4, h5, h6⟩ := hlo _ _ h2
    exact h1 y.1 (ms.2 ⟨hy, hTT.1 (F2.ltT _ _ ⟨y, ⟨m, hsa m hm'.1⟩, rfl, rfl, h4⟩).1, h5⟩) ⟨y, ⟨m, hsa m hm'.1⟩, rfl, rfl, h4⟩
  · obtain ⟨m, hm⟩ := hs
    refine ⟨⟨m, hsa m hm⟩, hm, fun y hy h2 => h0 ⟨m, ?_⟩⟩
    obtain ⟨h3, h4, h5, h6⟩ := hlo _ _ h2
    exact (ms (x := ⟨m, hsa m hm⟩)).2 ⟨hm, h3, h6⟩
end ROCF.Ln
