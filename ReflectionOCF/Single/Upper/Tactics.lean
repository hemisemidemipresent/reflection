import ReflectionOCF.LowerBound.Definability.ModelTools

/-!
# Faster tactics for definability inside models

`vz` proves that `fun q => q.1.….1.2` is a variable (or a constant) by reading off the projections; `dz [facts]` is `dx` with `vz`.
-/
namespace ROCF
open Lean Meta Elab Tactic

/-- The number of `Prod.fst` in `q.1.….1.2`. -/
partial def projDepth : Expr → Option Nat
  | e => match e.consumeMData with
    | .app (.app (.app (.const ``Prod.snd _) _) _) x => fsts x
    | .proj ``Prod 1 x => fsts x
    | _ => none
where fsts (x : Expr) : Option Nat := match x.consumeMData with
    | .bvar 0 => some 0
    | .app (.app (.app (.const ``Prod.fst _) _) _) y => (· + 1) <$> fsts y
    | .proj ``Prod 0 y => (· + 1) <$> fsts y
    | _ => none

/-- A proof of `Vr fun q : Γ => q.1.….1.2`, with `n` first projections; `inst : Ctx M Γ`. -/
partial def vrProof (M Γ : Expr) : Nat → MetaM Expr
  | 0 => do
    let .app (.app (.const ``Prod _) Γ') _ := (← whnfR Γ) | failure
    let i ← synthInstance (← mkAppM ``Ctx #[M, Γ'])
    return mkAppN (.const ``Ctx.Vr.z []) #[M, Γ', i]
  | n + 1 => do
    let .app (.app (.const ``Prod _) Γ') _ := (← whnfR Γ) | failure
    let i ← synthInstance (← mkAppM ``Ctx #[M, Γ'])
    let p ← vrProof M Γ' n
    let f := (← instantiateMVars (← inferType p)).appArg!
    return mkAppN (.const ``Ctx.Vr.s []) #[M, Γ', i, f, p]

elab "vz" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let args := t.getAppArgs
  unless t.getAppFn.isConstOf ``Ctx.Vr && args.size == 4 do throwError "vz: not a goal of the form Vr f"
  let (M, Γ, inst, f) := (args[0]!, args[1]!, args[2]!, args[3]!)
  let f ← if f.isLambda then pure f else etaExpand f
  let b := f.bindingBody!.headBeta
  if !b.hasLooseBVars then g.assign (mkAppN (.const ``Ctx.c []) #[M, Γ, inst, b])
  else match projDepth b with
    | some n => g.assign (← vrProof M Γ n)
    | none => evalTactic (← `(tactic| assumption))

/-- One atom from the definability fact `t`. -/
macro "dza" t:term : tactic => `(tactic| first
  | with_reducible exact $t (by vz) (by vz) | with_reducible exact $t (by vz) (by vz) (by vz) | with_reducible exact $t (by vz)
  | with_reducible exact Dq.any ($t (by vz) (by vz)) | with_reducible exact Dq.any ($t (by vz) (by vz) (by vz)) | with_reducible exact Dq.any ($t (by vz)))
macro "dz1" : tactic => `(tactic| first
  | with_reducible exact Dq.mem (by vz) (by vz) | with_reducible exact Dq.eq (by vz) (by vz)
  | with_reducible refine Dq.and ?_ ?_ | with_reducible refine Dq.or ?_ ?_ | with_reducible refine Dq.iff ?_ ?_ | with_reducible refine Dq.bex (by vz) ?_ | with_reducible refine Dq.ball (by vz) ?_
  | with_reducible refine Dq.not ?_ | with_reducible refine Dq.imp ?_ ?_ | with_reducible refine Dq.ex ?_ | with_reducible refine Dq.all ?_)
syntax "dz" "[" term,* "]" : tactic
macro_rules
  | `(tactic| dz [$as,*]) => `(tactic| repeat' first $[| dza $as]* | dz1)
section
variable {M : Type} {E : M → M → Prop} [Nonempty M]
set_option maxHeartbeats 400000
theorem z_up {Γ : Type} [Ctx M Γ] {f g l : Γ → M} (hf : Vr f) (hg : Vr g) (hl : Vr l) : Dq E true fun γ => Up E (f γ) (g γ) (l γ) := d_up hf hg hl
end
end ROCF
