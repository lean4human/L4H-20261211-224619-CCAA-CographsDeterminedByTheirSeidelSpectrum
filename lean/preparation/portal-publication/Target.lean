import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let p4Free := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    ¬ ∃ a b c d : Fin n,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d
  let seidelCharpoly := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    (Matrix.of (fun a b : Fin n =>
      if a = b then (0 : ℝ) else if G.Adj a b then -1 else 1)).charpoly
  exact ∀ (n : ℕ) (G : SimpleGraph (Fin n)), p4Free n G →
    ((∀ H : SimpleGraph (Fin n), seidelCharpoly n H = seidelCharpoly n G →
        Nonempty (SimpleGraph.Iso G H)) ↔ n ≤ 1)
