import Mathlib

def wishpool_target_prop : Prop :=
  let vertices := Bool ⊕ (Fin 8 ⊕ Fin 8)
  let adjacent (u v : vertices) : Prop :=
    match u, v with
    | .inl b, .inl d => b ≠ d
    | .inl b, .inr (.inl _) | .inr (.inl _), .inl b => b = false
    | .inl b, .inr (.inr _) | .inr (.inr _), .inl b => b = true
    | .inr _, .inr _ => False
  ∀ χ : SimpleGraph.TopEdgeLabeling (Fin 18) (Fin 3),
    ∃ (c : Fin 3) (f : vertices ↪ Fin 18),
      ∀ u v : vertices, adjacent u v → ¬ (χ.labelGraph c).Adj (f u) (f v)
