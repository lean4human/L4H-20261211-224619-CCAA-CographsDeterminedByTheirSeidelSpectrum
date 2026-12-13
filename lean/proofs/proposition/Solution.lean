import Target

open SimpleGraph Matrix

noncomputable def signs {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.of fun i j => if i = j then 0 else if G.Adj i j then -1 else 1

def toggle {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Prop) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (G.Adj i j ↔ (s i ↔ s j))
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, ⟨fun e => (h.2.mp e.symm).symm, fun u => (h.2.mpr u.symm).symm⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem toggle_spectrum {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Prop) :
    (signs (toggle G s)).charpoly = (signs G).charpoly := by
  classical
  let f (i : Fin n) : ℝ := if s i then -1 else 1
  let D := Matrix.diagonal f
  have inv : D * D = 1 := by
    rw [show D = Matrix.diagonal f from rfl, diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hs : s i <;> simp [f, hs]
    · simp [h]
  have conjugate : signs (toggle G s) = D * signs G * D := by
    ext i j
    simp only [D, diagonal_mul, mul_diagonal, signs, Matrix.of_apply]
    by_cases h : i = j
    · simp [h]
    by_cases hi : s i <;> by_cases hj : s j <;> by_cases e : G.Adj i j <;>
      simp [toggle, f, h, hi, hj, e]
  rw [conjugate, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, inv, one_mul]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G _
  constructor
  · intro det
    by_contra! hn
    let v : Fin n := ⟨0, by omega⟩
    let s (i : Fin n) := G.Adj v i
    let t (i : Fin n) := i = v ∨ G.Adj v i
    obtain ⟨a⟩ := det (toggle G s) (toggle_spectrum G s)
    obtain ⟨b⟩ := det (toggle G t) (toggle_spectrum G t)
    let e : toggle G s ≃g toggle G t := a.symm.trans b
    have alone (i : Fin n) : ¬ (toggle G s).Adj v i := by
      simp [toggle, s]
    have all (i : Fin n) (hi : i ≠ v) : (toggle G t).Adj i v := by
      simp [toggle, t, hi, hi.symm, adj_comm (u := i) (v := v)]
    have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    by_cases h : e v = v
    · obtain ⟨w,hw⟩ := exists_ne v
      have edge := (all w hw).symm
      rw [← h] at edge
      exact alone (e.symm w) (e.map_rel_iff.mp (by simpa using edge))
    exact alone (e.symm v) (e.map_rel_iff.mp (by simpa using all (e v) h))
  · intro hn H _
    have _ : Subsingleton (Fin n) := Fintype.card_le_one_iff_subsingleton.mp (by simpa)
    have eq : G = H := by
      ext i j
      rw [Subsingleton.elim i j]
      simp
    subst H
    exact ⟨SimpleGraph.Iso.refl⟩
