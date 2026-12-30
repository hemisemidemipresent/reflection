import ReflectionOCF.UpperBound.Models.Reflection

/-! # Reflection of strict `Π_n` formulas, for every `n`: the sentences -/
namespace ROCF
namespace G
/-- `φ` with its unbounded quantifiers restricted to `v_z`. -/
def rlz : {n m : ℕ} → G n → (Fin n → Fin m) → Fin m → G m
  | _, _, mem i j, f, z => mem (f i) (f j)
  | _, _, neg φ, f, z => neg (φ.rlz f z)
  | _, _, and φ ψ, f, z => and (φ.rlz f z) (ψ.rlz f z)
  | _, _, all φ, f, z => ball z (φ.rlz (Fin.cons 0 (Fin.succ ∘ f)) z.succ)
  | _, _, ball i φ, f, z => ball (f i) (φ.rlz (Fin.cons 0 (Fin.succ ∘ f)) z.succ)
/-- `φ(p) → ∃ z (z closed, p ∈ z, φ(p)^z)` -/
def rfN {n : ℕ} (φ : G n) : G n := imp φ (ex (and (chi.ren fun _ => 0) (and inZ (φ.rlz Fin.succ 0))))
/-- Restriction to a transitive set is satisfaction in that set. -/
theorem s_rlz {M : Type} {E : M → M → Prop} {z : M} (hz : ∀ x, E x z → ∀ y, E y x → E y z) : ∀ {n m : ℕ} (φ : G n) (f : Fin n → Fin m) (zi : Fin m)
    (e : Fin n → {y // E y z}) (e' : Fin m → M), e' zi = z → (∀ i, e' (f i) = (e i).1) → (SatG E (φ.rlz f zi) e' ↔ SatG (inner E z) φ e)
  | _, _, mem i j, f, zi, e, e', h1, h2 => by show E _ _ ↔ E _ _; rw [h2, h2]
  | _, _, neg φ, f, zi, e, e', h1, h2 => not_congr (s_rlz hz φ f zi e e' h1 h2)
  | _, _, and φ ψ, f, zi, e, e', h1, h2 => and_congr (s_rlz hz φ f zi e e' h1 h2) (s_rlz hz ψ f zi e e' h1 h2)
  | _, _, all φ, f, zi, e, e', h1, h2 => by
    have key : ∀ x : {y // E y z}, _ := fun x => s_rlz hz φ (Fin.cons 0 (Fin.succ ∘ f)) zi.succ (Fin.cons x e) (Fin.cons x.1 e') (by simpa using h1)
      fun i => Fin.cases rfl (fun i => by simpa using h2 i) i
    show (∀ x, E x (e' zi) → _) ↔ ∀ x, _
    rw [h1]
    exact ⟨fun h x => (key x).1 (h x.1 x.2), fun h x hx => (key ⟨x, hx⟩).2 (h ⟨x, hx⟩)⟩
  | _, _, ball i φ, f, zi, e, e', h1, h2 => by
    have key : ∀ x : {y // E y z}, _ := fun x => s_rlz hz φ (Fin.cons 0 (Fin.succ ∘ f)) zi.succ (Fin.cons x e) (Fin.cons x.1 e') (by simpa using h1)
      fun i => Fin.cases rfl (fun i => by simpa using h2 i) i
    show (∀ x, E x (e' (f i)) → _) ↔ ∀ x : {y // E y z}, E x.1 (e i).1 → _
    rw [h2]
    exact ⟨fun h x hx => (key x).1 (h x.1 hx), fun h x hx => (key ⟨x, hz _ (e i).2 x hx⟩).2 (h ⟨x, hz _ (e i).2 x hx⟩ hx)⟩
end G
end ROCF
