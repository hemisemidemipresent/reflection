import ReflectionOCF.LowerBound.WellOrdering.FactsInModels1

/-!
# From the facts on terms to the facts in a model
-/
namespace ROCF.Ln
open Lb (im1 im2 im3 I1 I2 I3 I2l I2r In Un un_lst)
open Fml
set_option linter.unusedVariables false

theorem Fl.of_fg {C : Type} {R : Rl C} {L n : ℕ} (F : Fg R L n) : Fl (fun _ => True) R L n where
  ltT _ _ _ := ⟨trivial, trivial⟩
  tr _ _ h _ h1 := F.tr h h1
  irr _ _ h e := by subst e; exact F.irr h
  tot _ _ _ _ := F.tot
  VT _ _ := trivial
  KV _ _ h := F.KV h
  crM _ _ _ h := F.crM h
  Bt1 _ _ h := F.Bt1 h
  BtT _ _ h _ h1 h2 h3 := F.BtT h h2 h3 h1
  climb _ h _ h1 h2 := F.climb h h1 h2
  crV _ _ _ h := ⟨(F.crV h).1, (F.crV h).2, trivial⟩
  cr9 _ _ _ h h1 h2 := F.cr9 h1 h2 h
  dgE _ h := by obtain ⟨z, h⟩ := F.dgE h; exact ⟨z, trivial, h⟩
  dg1 _ _ h _ h1 := F.dg1 h h1
  dgB _ _ h := ⟨trivial, F.dgB h⟩
  CmV _ _ h := ⟨trivial, F.CmV h⟩
  CmS _ h _ h1 := F.CmS h h1
  Cmax _ _ h := F.Cmax h
  CmLe _ _ h _ h1 h2 := F.CmLe h2 h1 h
  Vk _ h := F.Vk h
  arV _ _ h := F.arV h
  Kar _ _ h := F.Kar h
  stE _ h := F.stE h
  stB _ _ h := ⟨(F.stB h).1, trivial, (F.stB h).2⟩
  st1 _ _ h _ h1 := F.st1 h h1
  NxV _ h := F.NxV h
  stN _ _ h h1 := F.stN h1 h
  NxK _ _ h h1 := F.NxK h1 h
  NxB _ _ h h1 := F.NxB h1 h
  tri _ _ h _ h1 _ h2 := F.tri h h1 h2
  sc1 _ _ h := F.sc1 h
  sc2 _ _ h _ h1 := F.sc2 h h1
  sc3 _ _ h := F.sc3 h
  scN _ _ h h1 := F.scN h1 h
  z0T := trivial
  z0l _ _ h e := by subst e; exact F.z0l h
  SnT _ _ _ h := ⟨trivial, trivial, trivial, F.SnT h⟩
  dec _ _ h := F.dec h
  mid _ _ _ h _ h1 h2 := F.mid h h1 h2
  LEs _ _ _ h _ h1 := F.LEs h h1
  lead _ _ h := by obtain ⟨e, h⟩ := F.lead h; exact ⟨e, trivial, h⟩
  Bd0 _ h := F.Bd0 h
  BdS _ hk _ h := (F.BdS (List.mem_range.1 hk) h).imp_right fun ⟨e, h⟩ => ⟨e, trivial, h⟩
  BdD _ hk _ h _ h1 := F.BdD (Nat.lt_succ_iff.1 (List.mem_range.1 hk)) h h1
  sbV _ _ _ h := ⟨(F.sbV h).1, (F.sbV h).2, trivial⟩
  sbA _ _ _ h _ h1 := F.sbA h h1
  sbC _ h _ _ h1 := F.sbC h h1
  sbK _ _ _ h _ h1 := F.sbK h h1
  sbI _ _ _ h _ h1 h2 := F.sbI h h1 h2
  sbH _ _ _ h _ h1 h2 := F.sbH h2 h h1
  sbR _ h _ h1 _ _ h2 h3 := F.sbR h h1 h2 h3
  hsT _ _ _ := trivial
  ixV _ _ h := F.ixV h
  ixS _ _ h _ h1 _ h2 := F.ixS h h1 h2
  ixB _ h _ h1 h2 := F.ixB h h1 h2
  BlI _ _ h := F.BlI h
  BlC _ _ h h1 _ h2 := F.BlC h2 h h1
  top _ h := F.top h
  coA _ _ h := F.coA h
  coS _ _ h _ _ h1 h2 := F.coS h2 h h1
  coC _ _ h _ h1 _ h2 := F.coC h2 h h1
  kyT _ _ _ := ⟨trivial, trivial⟩
  lwT _ _ _ := ⟨trivial, trivial⟩
  cfT _ _ _ := trivial
  upT _ _ _ _ := ⟨trivial, trivial⟩
  tpT _ _ _ := ⟨trivial, trivial⟩
  ru _ _ h h1 _ h2 _ h3 _ h4 := F.ru h h1 h2 h3 h4
  ruK _ _ h e _ h1 _ h2 := by subst e; exact F.ruK h h1 h2
  ruN _ _ h h1 _ h2 _ h3 := F.ruN h1 h h2 h3
  up _ _ _ h _ h1 := F.up h h1
  tp _ _ h _ h1 := F.tp h h1
  lv1 _ _ h := F.lv1 h
  lv2 _ hj _ h _ h1 := F.lv2 (List.mem_range.1 hj) h h1
  lv3 _ hj _ hj' _ h h1 := F.lv3 (List.mem_range.1 hj) (List.mem_range.1 hj') h h1
  lvK _ _ h := F.lvK h
theorem Fl.fc {M : Type} {E : M → M → Prop} {S : M} {R : Rl M} {L n : ℕ} (F : Fl (fun x => E x S) R L n) (hB : ∀ k x, R.Bd k x → k ≤ n)
    (hi : ∀ P : M → Prop, Dq E false (fun q : Unit × M => P q.2) → (∀ x, E x S → (∀ y, E y S → R.Sm y x → P y) → P x) → ∀ x, E x S → P x) :
    Fc E S R L n where
  ltT h := F.ltT _ _ h
  tr h h1 := F.tr _ _ h _ h1
  irr h := F.irr _ _ h rfl
  tot h h1 := F.tot _ h _ h1
  VT h := F.VT _ h
  KV h := F.KV _ _ h
  crM h := F.crM _ _ _ h
  Bt1 h := F.Bt1 _ _ h
  BtT h h1 h2 h3 := F.BtT _ _ h _ h3 h1 h2
  climb h h1 h2 := F.climb _ h _ h1 h2
  crV h := F.crV _ _ _ h
  cr9 h h1 h2 := F.cr9 _ _ _ h2 h h1
  dgE h := F.dgE _ h
  dg1 h h1 := F.dg1 _ _ h _ h1
  dgB h := F.dgB _ _ h
  CmV h := F.CmV _ _ h
  CmS h h1 := F.CmS _ h _ h1
  Cmax h := F.Cmax _ _ h
  CmLe h h1 h2 := F.CmLe _ _ h2 _ h1 h
  Vk h := F.Vk _ h
  arV h := F.arV _ _ h
  Kar h := F.Kar _ _ h
  stE h := F.stE _ h
  stB h := F.stB _ _ h
  st1 h h1 := F.st1 _ _ h _ h1
  NxV h := F.NxV _ h
  stN h h1 := F.stN _ _ h1 h
  NxK h h1 := F.NxK _ _ h1 h
  NxB h h1 := F.NxB _ _ h1 h
  tri h h1 h2 := F.tri _ _ h _ h1 _ h2
  sc1 h := F.sc1 _ _ h
  sc2 h h1 := F.sc2 _ _ h _ h1
  sc3 h := F.sc3 _ _ h
  scN h h1 := F.scN _ _ h1 h
  z0T := F.z0T
  z0l h := F.z0l _ _ h rfl
  SnT h := F.SnT _ _ _ h
  dec h h1 := F.dec _ h h1
  mid h h1 h2 := F.mid _ _ _ h _ h1 h2
  LEs h h1 := F.LEs _ _ _ h _ h1
  lead h h1 := F.lead _ h h1
  Bd0 h := F.Bd0 _ h
  BdS h := F.BdS _ (List.mem_range.2 (hB _ _ h)) _ h
  BdD h h1 := F.BdD _ (List.mem_range.2 (Nat.lt_succ_iff.2 (hB _ _ h))) _ h _ h1
  sbV h := F.sbV _ _ _ h
  sbA h h1 := F.sbA _ _ _ h _ h1
  sbC h h1 := F.sbC _ h _ _ h1
  sbK h h1 := F.sbK _ _ _ h _ h1
  sbI h h1 h2 := F.sbI _ _ _ h _ h1 h2
  sbH h h1 h2 := F.sbH _ _ _ h1 _ h2 h
  sbR h h1 h2 h3 h4 := F.sbR _ h _ h1 _ h2 h3 h4
  hsT h := F.hsT _ _ h
  ixV h := F.ixV _ _ h
  ixS h h1 h2 := F.ixS _ _ h _ h1 _ h2
  ixB h h1 h2 := F.ixB _ h _ h1 h2
  BlI h := F.BlI _ _ h
  BlC h h1 h2 := F.BlC _ _ h1 h2 _ h
  top h := F.top _ h
  coA h := F.coA _ _ h
  coS h h1 h2 := F.coS _ _ h1 _ _ h2 h
  coC h h1 h2 := F.coC _ _ h1 _ h2 _ h
  kyT h := F.kyT _ _ h
  lwT h := F.lwT _ _ h
  cfT h := F.cfT _ _ h
  upT h := F.upT _ _ _ h
  tpT h := F.tpT _ _ h
  ru h h1 h2 h3 h4 := F.ru _ _ h h1 _ h2 _ h3 _ h4
  ruK h h1 h2 := F.ruK _ _ h rfl _ h1 _ h2
  ruN h h1 h2 h3 := F.ruN _ _ h1 h _ h2 _ h3
  up h h1 := F.up _ _ _ h _ h1
  tp h h1 := F.tp _ _ h _ h1
  lv1 h := F.lv1 _ _ h
  lv2 hj h h1 := F.lv2 _ (List.mem_range.2 hj) _ h _ h1
  lv3 hj hj' h h1 := F.lv3 _ (List.mem_range.2 hj) _ (List.mem_range.2 hj') _ h h1
  lvK h := F.lvK _ _ h
  ind := hi

/-! ## Relations given by formulas -/
/-- Formulas for `T`, a relation `G x m` ("`m` bounds the size of `x`"), and all relations. -/
structure Fms where
  (T V Nx : Fml 1)
  (G lt Bt Bl dg Cm ar Sc st LE Sm ix Hs Ky Cf Lw ll Tp : Fml 2)
  (Cr Sn Sb Up : Fml 3)
  (Bd Lv : ℕ → Fml 1)
section
variable (F : Fms) (n : ℕ) {N : Type} (E : N → N → Prop)
def Fms.TT (x : N) : Prop := Sat E F.T ![x]
def Fms.GG (x m : N) : Prop := Sat E F.G ![x, m]
def Fms.RR (a b : N) : Rl N where
  V x := Sat E F.V ![x]
  Nx x := Sat E F.Nx ![x]
  lt x y := Sat E F.lt ![x, y]
  Bt x y := Sat E F.Bt ![x, y]
  Bl x y := Sat E F.Bl ![x, y]
  dg x y := Sat E F.dg ![x, y]
  Cm x y := Sat E F.Cm ![x, y]
  ar x y := Sat E F.ar ![x, y]
  Sc x y := Sat E F.Sc ![x, y]
  st x y := Sat E F.st ![x, y]
  LE x y := Sat E F.LE ![x, y]
  Sm x y := Sat E F.Sm ![x, y]
  ix x y := Sat E F.ix ![x, y]
  Hs x y := Sat E F.Hs ![x, y]
  Ky x y := Sat E F.Ky ![x, y]
  Cf x y := Sat E F.Cf ![x, y]
  Lw x y := Sat E F.Lw ![x, y]
  ll x y := Sat E F.ll ![x, y]
  Tp x y := Sat E F.Tp ![x, y]
  Cr x y z := Sat E F.Cr ![x, y, z]
  Sn x y z := Sat E F.Sn ![x, y, z]
  Sb x y z := Sat E F.Sb ![x, y, z]
  Up x y z := Sat E F.Up ![x, y, z]
  Bd k x := k ≤ n ∧ Sat E (F.Bd k) ![x]
  Lv k x := Sat E (F.Lv k) ![x]
  kk := a
  z0 := b
/-- Sizes are well-founded. -/
def Fms.Wu (a b : N) : Prop := (∀ x, F.TT E x → ∃ m, F.GG E x m) ∧ ∀ y x, (F.RR n E a b).Sm y x → ∀ m, F.GG E x m → ∃ k u, E k u ∧ E u m ∧ F.GG E y k
end
section
variable {k : ℕ}
theorem Un.f1 (φ : Fml 1) (i : Fin k) : Un k fun N E v => Sat E φ ![v i] := (Un.s1 (R := fun N E x => Sat E φ ![x]) ⟨φ, fun N E v => iff_of_eq (congrArg _ (by funext i; fin_cases i; rfl))⟩ i)
theorem Un.f2 (φ : Fml 2) (i j : Fin k) : Un k fun N E v => Sat E φ ![v i, v j] := (Un.s2 (R := fun N E x y => Sat E φ ![x, y]) ⟨φ, fun N E v => iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))⟩ i j)
theorem Un.f3 (φ : Fml 3) (i j l : Fin k) : Un k fun N E v => Sat E φ ![v i, v j, v l] :=
  (Un.s3 (R := fun N E x y z => Sat E φ ![x, y, z]) ⟨φ, fun N E v => iff_of_eq (congrArg _ (by funext i; fin_cases i <;> rfl))⟩ i j l)
theorem Un.ct (p : Prop) : Un k fun _ _ _ => p := by by_cases h : p; exacts [Un.tr.cg fun _ _ _ => by simp [h], Un.tr.not.cg fun _ _ _ => by simp [h]]
theorem Un.exN {R : ℕ → ∀ N : Type, (N → N → Prop) → (Fin k → N) → Prop} (n : ℕ) (h : ∀ i, Un k (R i)) : Un k fun N E v => ∃ i, i < n ∧ R i N E v :=
  ((un_lst (R := fun i N E v => ¬ R i N E v) (List.range n) fun i _ => (h i).not).not).cg fun N E v => by simp
end
macro "ug" : tactic => `(tactic| repeat' first
  | exact Un.f1 _ _ | exact Un.f2 _ _ _ | exact Un.f3 _ _ _ _ | exact Un.mem _ _ | exact Un.eq _ _
  | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.exN _ fun _ => ?_
  | with_reducible refine un_lst _ fun _ _ => ?_
  | exact Un.ct _ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_)
set_option maxHeartbeats 8000000 in
theorem un_fl (F : Fms) (L n : ℕ) : Un 2 fun N E v => Fl (F.TT E) (F.RR n E (v 0) (v 1)) L n := by
  refine Un.cg (fun N E v => fl_iff.symm) ?_
  simp only [Fms.TT, Fms.RR, Rl.K, leR]
  repeat' with_reducible refine Un.and ?_ ?_
  all_goals (ug; done)
theorem un_wu (F : Fms) (n : ℕ) : Un 2 fun N E v => F.Wu n E (v 0) (v 1) := by
  simp only [Fms.Wu, Fms.TT, Fms.RR, Fms.GG]
  ug
end ROCF.Ln
