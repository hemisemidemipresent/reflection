import ReflectionOCF.Single.Upper.FactsForModels
import ReflectionOCF.LowerBound.WellOrdering.LeastElements
import ReflectionOCF.Single.Upper.Main

/-!
# Relations given by formulas, inside models

`Fms`: formulas for all relations. `least_F`: in a model of `KP + Π_{n+3}`-reflection, a set of values has a least element, if the facts hold for the relations given by the formulas.
-/
namespace ROCF.Sw
open Lb (im1 im2 im3 I1 I2 I3 I2l I2r In Un un_lst rl)
open Ln (Un.f1 Un.f2 Un.f3 Un.ct Un.exN fq1 fq2 fq3)
open Fml
set_option linter.unusedVariables false

theorem Fl.fc {M : Type} {E : M → M → Prop} {S : M} {R : Rl M} {n : ℕ} (F : Fl (fun x => E x S) R n)
    (hi : ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → (∀ x, E x S → (∀ y, E y S → R.Sm y x → P y) → P x) → ∀ x, E x S → P x) :
    Fc E S R n := by
  have m1 : ∀ {j}, j ≤ n → j ∈ List.range (n + 1) := fun h => List.mem_range.2 (Nat.lt_succ_iff.2 h)
  have m2 : ∀ {j}, j < n + 1 → j ∈ List.range (n + 1) := fun h => List.mem_range.2 h
  have m3 : ∀ {j}, j < n → j ∈ List.range n := fun h => List.mem_range.2 h
  exact {
    ltT := fun h => F.ltT _ _ h
    tr := fun h h1 => F.tr _ _ h _ h1
    irr := fun h => F.irr _ _ h rfl
    tot := fun h h1 => F.tot _ h _ h1
    ObT := fun h => F.ObT _ h
    VO := fun h => F.VO _ h
    z0T := F.z0T
    z0l := fun h => F.z0l _ _ h rfl
    KV := fun h => F.KV _ _ h
    crM := fun h => F.crM _ _ _ h
    crV := fun h => F.crV _ _ _ h
    Bt1 := fun h => F.Bt1 _ _ h
    BtT := fun h h1 h2 h3 => F.BtT _ _ h _ h3 h1 h2
    climb := fun h h1 h2 => (F.climb _ h _ h1 h2).imp id (Or.imp id fun ⟨τ, a, b, c⟩ => ⟨τ, b, a, c⟩)
    ksI := fun h => F.ksI _ _ h
    tri := fun h h1 h2 => F.tri _ _ h _ h1 _ h2
    stE := fun h => F.stE _ h
    stB := fun h => F.stB _ _ h
    st1 := fun h h1 => F.st1 _ _ h _ h1
    coA := fun h => F.coA _ _ h
    dgE := fun h => F.dgE _ h
    dg1 := fun h h1 => F.dg1 _ _ h _ h1
    dgB := fun h => F.dgB _ _ h
    coD := fun h h1 h2 => F.coD _ _ h _ h1 _ h2
    dlE := fun h => F.dlE _ _ h
    dl1 := fun h h1 => F.dl1 _ _ h _ h1
    BlI := fun h => F.BlI _ _ h
    hsT := fun h => F.hsT _ _ h
    sbV := fun h => F.sbV _ _ _ h
    sbK := fun h h1 => F.sbK _ _ _ h _ h1
    sbH := fun h h1 h2 => F.sbH _ _ _ h1 _ h2 h
    sbR := fun h h1 h2 => F.sbR _ _ _ h _ h1 _ h2
    rtN := fun h h1 => F.rtN _ _ h _ h1
    tmO := fun h => F.tmO _ h
    tmV := fun h => F.tmV _ h
    tmD := fun h h1 => F.tmD _ _ h h1
    tmC := fun h => F.tmC _ h
    rtV := fun h => F.rtV _ _ h
    coT := fun h => F.coT _ _ h
    SnT := fun h => F.SnT _ _ _ h
    dec := fun h h1 => F.dec _ h h1
    mid := fun h h1 h2 => F.mid _ _ _ h _ h1 h2
    moE := fun h => F.moE _ _ _ h
    moT := fun h => F.moT _ _ _ h
    moL := fun h h1 h2 => F.moL _ _ _ h _ _ _ h1 h2
    Bd0 := fun h => F.Bd0 _ h
    BdM := fun hk hz h h1 => F.BdM _ (m3 hk) _ _ _ h hz _ _ _ h1 rfl
    BdD := fun hk h h1 => F.BdD _ (m1 hk) _ h _ h1
    BdU := fun hk h => F.BdU _ (m3 hk) _ h
    lxE := fun h => F.lxE _ h
    lx1 := fun h h1 => F.lx1 _ _ h _ h1
    lxT := fun h => F.lxT _ _ h
    lxB := fun hk h h1 => F.lxB _ (m3 hk) _ _ h1 h
    dfi := fun h => (F.dfi _ _ h).imp id (Or.imp id fun ⟨σ, h1, h2, h3⟩ => ⟨σ, h1, h2, fun c hc =>
      let ⟨h4, c', h5, h6, h7⟩ := h3 c hc; ⟨h4, c', h5, h6, fun θ d hd => h7 θ c d hd rfl⟩⟩)
    hsZ := F.hsZ
    crZ := fun h => F.crZ _ _ _ h rfl
    idT := fun hj h => F.idT _ (m1 hj) _ _ _ h
    idI := fun hj h h1 => F.idI _ (m1 hj) _ _ _ h _ _ _ h1 rfl
    idU := fun hj h h1 => F.idU _ (m1 hj) _ _ _ h _ _ _ h1 rfl rfl
    idE := fun hj h h1 h2 => by obtain ⟨k, _, _, h3, rfl, rfl⟩ := F.idE _ (m1 hj) _ h _ h1 h2; exact ⟨k, h3⟩
    llL := fun hj hj' h h1 => F.llL _ (m1 hj) _ (m1 hj') _ h _ h1
    lv1 := fun h => F.lv1 _ _ h
    lv2 := fun hj h h1 => F.lv2 _ (m2 hj) _ h _ h1
    lv3 := fun hj hj' h h1 => F.lv3 _ (m2 hj) _ (m2 hj') _ h h1
    lvK := fun h => F.lvK _ _ h
    kyT := fun h => F.kyT _ _ h
    cfT := fun h => F.cfT _ _ h
    k0 := fun h => F.k0 _ _ h rfl
    c0 := fun h => F.c0 _ _ h rfl
    ciE := fun hj h => F.ciE _ (m1 hj) _ _ _ h
    ciI := fun hj h h0 => F.ciI _ (m1 hj) _ _ _ h h0
    ciS := fun hj h0 h h1 => F.ciS _ (m3 hj) _ _ h h0 _ _ _ h1 rfl
    ciT := fun hj h => by
      obtain ⟨j', h1, h2, i', ξ', b', h3, rfl, rfl, h4⟩ := F.ciT _ (m1 hj) _ _ _ h
      exact ⟨j', h1, h2, ξ', h3, h4⟩
    lwD := fun hj h h1 => F.lwD _ (m1 hj) _ _ _ h _ h1
    tg1 := fun h h1 => F.tg1 _ _ h _ h1
    lwM := fun hj h h1 h2 h3 h4 => F.lwM _ (m1 hj) _ _ _ h _ h1 _ _ _ h2 rfl _ h3 h4
    rq := fun {j k ξ b ζ} hj h h1 h2 {ν c0} hν hc => by
      obtain ⟨ν', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := F.rq _ (m1 hj) _ _ _ h _ h1 h2 ν hν c0 hc
      exact ⟨ν', a1, a2, fun i => ⟨a3 i, fun h => h.elim (fun h => a4 i _ _ h rfl rfl) fun h => a5 i h.1 h.2⟩, fun c => ⟨a6 c, fun h => h.elim (a7 c) fun h => h.elim (a8 c) fun h => h ▸ a9⟩⟩
    ind := hi }

/-! ## Relations given by formulas -/
/-- Formulas for `T`, a relation `G x m` ("`m` bounds the size of `x`"), and all relations. -/
structure Fms where
  (T Ob V Tm : Fml 1)
  (G lt Bt Bl Ks dg dl Co Rt st Sm Hs Lx Ky Cf Lw ll Tg : Fml 2)
  (Cr Sb Sn Mo : Fml 3)
  (Bd Lv : ℕ → Fml 1)
  (Id Ci : ℕ → Fml 3)
section
variable (F : Fms) {N : Type} (E : N → N → Prop)
def Fms.TT (x : N) : Prop := Sat E F.T ![x]
def Fms.GG (x m : N) : Prop := Sat E F.G ![x, m]
def Fms.RR (z : N) : Rl N where
  Ob x := Sat E F.Ob ![x]
  V x := Sat E F.V ![x]
  Tm x := Sat E F.Tm ![x]
  lt x y := Sat E F.lt ![x, y]
  Bt x y := Sat E F.Bt ![x, y]
  Bl x y := Sat E F.Bl ![x, y]
  Ks x y := Sat E F.Ks ![x, y]
  dg x y := Sat E F.dg ![x, y]
  dl x y := Sat E F.dl ![x, y]
  Co x y := Sat E F.Co ![x, y]
  Rt x y := Sat E F.Rt ![x, y]
  st x y := Sat E F.st ![x, y]
  Sm x y := Sat E F.Sm ![x, y]
  Hs x y := Sat E F.Hs ![x, y]
  Lx x y := Sat E F.Lx ![x, y]
  Ky x y := Sat E F.Ky ![x, y]
  Cf x y := Sat E F.Cf ![x, y]
  Lw x y := Sat E F.Lw ![x, y]
  ll x y := Sat E F.ll ![x, y]
  Tg x y := Sat E F.Tg ![x, y]
  Cr x y z := Sat E F.Cr ![x, y, z]
  Sb x y z := Sat E F.Sb ![x, y, z]
  Sn x y z := Sat E F.Sn ![x, y, z]
  Mo x y z := Sat E F.Mo ![x, y, z]
  Bd k x := Sat E (F.Bd k) ![x]
  Lv k x := Sat E (F.Lv k) ![x]
  Id k x y z := Sat E (F.Id k) ![x, y, z]
  Ci k x y z := Sat E (F.Ci k) ![x, y, z]
  z0 := z
/-- Sizes are well-founded. -/
def Fms.Wu (z : N) : Prop := (∀ x, F.TT E x → ∃ m, F.GG E x m) ∧ ∀ y x, (F.RR E z).Sm y x → ∀ m, F.GG E x m → ∃ k u, E k u ∧ E u m ∧ F.GG E y k
end
set_option maxHeartbeats 8000000 in
theorem un_fl (F : Fms) (n : ℕ) : Un 1 fun N E v => Fl (F.TT E) (F.RR E (v 0)) n := by
  refine Un.cg (fun N E v => fl_iff.symm) ?_
  simp only [Fms.TT, Fms.RR, Rl.K, leR, iff_iff_implies_and_implies]
  repeat' with_reducible refine Un.and ?_ ?_
  all_goals (ug; done)
theorem un_wu (F : Fms) : Un 1 fun N E v => F.Wu E (v 0) := by
  simp only [Fms.Wu, Fms.TT, Fms.RR, Fms.GG]
  ug
section
variable {M : Type} {E : M → M → Prop} [Nonempty M] {a : M} (F : Fms)
/-- The relations in the model. -/
def Fms.RM (z : In E a) : Rl M := imR Subtype.val (F.RR (inner E a) z)
theorem dr_RM (z : In E a) : DR E (F.RM z) where
  Ob := fq1 _
  V := fq1 _
  Tm := fq1 _
  lt := fq2 _
  Bt := fq2 _
  Bl := fq2 _
  Ks := fq2 _
  dg := fq2 _
  dl := fq2 _
  Co := fq2 _
  Rt := fq2 _
  st := fq2 _
  Hs := fq2 _
  Lx := fq2 _
  Ky := fq2 _
  Cf := fq2 _
  Lw := fq2 _
  ll := fq2 _
  Tg := fq2 _
  Cr := fq3 _
  Sb := fq3 _
  Sn := fq3 _
  Mo := fq3 _
  Bd k := fq1 _
  Lv k := fq1 _
  Id k := fq3 _
  Ci k := fq3 _
end
theorem least_F {M : Type} {E : M → M → Prop} {n : ℕ} (H : ModelKPRef E (n + 3)) (hn : 1 ≤ n) (F : Fms) {a : M} {z : In E a}
    (F1 : Fl (F.TT (inner E a)) (F.RR (inner E a) z) n) (W : F.Wu (inner E a) z) (lo : Fml 2)
    (hlo : ∀ x y : In E a, Sat (inner E a) lo ![x, y] → (F.RR (inner E a) z).lt x y ∧ (F.RR (inner E a) z).Tm x ∧ (F.RR (inner E a) z).Tm y)
    (s : M) (hs : ∃ y, E y s) (hsa : ∀ y, E y s → E y a) : ∃ m : In E a, E m.1 s ∧ ∀ y : In E a, E y.1 s → ¬ Sat (inner E a) lo ![y, m] := by
  haveI := H.nonempty
  have H3 : ModelKPRef E 3 := H.mono (by omega)
  have inj : Function.Injective (Subtype.val : In E a → M) := Subtype.val_injective
  have D := dr_RM (E := E) F z
  -- the set of terms
  obtain ⟨T, hT⟩ := sep_dq H3 (R := fun (_ : Unit) x => im1 Subtype.val (F.TT (inner E a)) x) (fq1 F.T) () a
  have hT' : (fun x => E x T) = im1 Subtype.val (F.TT (inner E a)) :=
    funext fun x => propext ((hT x).trans ⟨fun h => h.2, fun h => ⟨by obtain ⟨y, rfl, _⟩ := h; exact y.2, h⟩⟩)
  have hTT : ∀ {x : In E a}, E x.1 T ↔ F.TT (inner E a) x := fun {x} => (iff_of_eq (congrFun hT' x.1)).trans (I1 inj)
  have F2 : Fl (fun x => E x T) (F.RM z) n := by rw [hT']; exact F1.im inj
  have FF : Fc E T (F.RM z) n := by
    refine F2.fc fun P hP h => ?_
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
  obtain ⟨s', hs'⟩ := sep_dq H3 (R := fun (_ : Unit) x => (F.RM z).Tm x) D.Tm () s
  have ms : ∀ {x : In E a}, E x.1 s' ↔ E x.1 s ∧ (F.RR (inner E a) z).Tm x := fun {x} => (hs' _).trans (and_congr_right fun _ => I1 inj)
  by_cases h0 : ∃ y, E y s'
  · obtain ⟨m, hm, h1⟩ := least H3 D FF hn H h0 fun y hy => ((hs' y).1 hy).2
    have hm' := (hs' m).1 hm
    refine ⟨⟨m, hsa m hm'.1⟩, hm'.1, fun y hy h2 => ?_⟩
    obtain ⟨h4, h5, h6⟩ := hlo _ _ h2
    exact h1 y.1 (ms.2 ⟨hy, h5⟩) ⟨y, ⟨m, hsa m hm'.1⟩, rfl, rfl, h4⟩
  · obtain ⟨m, hm⟩ := hs
    refine ⟨⟨m, hsa m hm⟩, hm, fun y hy h2 => h0 ⟨m, ?_⟩⟩
    obtain ⟨h4, h5, h6⟩ := hlo _ _ h2
    exact (ms (x := ⟨m, hsa m hm⟩)).2 ⟨hm, h6⟩
end ROCF.Sw
