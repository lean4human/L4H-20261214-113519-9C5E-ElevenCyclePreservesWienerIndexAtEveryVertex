import Target

open SimpleGraph

private theorem soltesDistance {V : Type} (G : SimpleGraph V) (D : V → V → ℕ)
    (zero : ∀ u v, D u v = 0 ↔ u = v)
    (step : ∀ u v z, G.Adj u v → D u z ≤ D v z + 1)
    (next : ∀ u z, u ≠ z → ∃ v, G.Adj u v ∧ D u z = D v z + 1) :
    G.Preconnected ∧ ∀ u z, G.dist u z = D u z := by
  have walkOfDistance (u z : V) : ∃ w : G.Walk u z, w.length = D u z := by
    have aux (n : ℕ) : ∀ a, D a z = n → ∃ w : G.Walk a z, w.length = n := by
      induction n with
      | zero =>
        intro a h
        obtain rfl := (zero a z).mp h
        exact ⟨Walk.nil, rfl⟩
      | succ n ih =>
        intro a h
        have different : a ≠ z := by
          intro e
          have hz := (zero a z).mpr e
          omega
        obtain ⟨b, hab, decrease⟩ := next a z different
        obtain ⟨w, length⟩ := ih b (by omega)
        exact ⟨Walk.cons hab w, by simp [length]⟩
    exact aux (D u z) u rfl
  have lower {u z : V} (w : G.Walk u z) : D u z ≤ w.length := by
    induction w with
    | nil => simpa using (zero _ _).mpr rfl
    | @cons a b c adj tail ih =>
      have edge := step a b c adj
      simp only [Walk.length_cons]
      omega
  have connected : G.Preconnected := fun u v =>
    ⟨(walkOfDistance u v).choose⟩
  refine ⟨connected, fun u z => le_antisymm ?_ ?_⟩
  · obtain ⟨w, hlen⟩ := walkOfDistance u z
    rw [← hlen]
    exact G.dist_le w
  · obtain ⟨w, hlen⟩ := (connected u z).exists_walk_length_eq_dist
    exact hlen ▸ lower w

private def elevenDistance (u z : Fin 11) : ℕ :=
  min (u - z).val (z - u).val

private def deletedDistance (x : Fin 11) (u z : {v : Fin 11 // v ∉ ({x} : Finset (Fin 11))}) : ℕ :=
  let a := (u.val - x - 1).val
  let b := (z.val - x - 1).val
  (a - b) + (b - a)

private theorem cycleCertificate :
    (cycleGraph 11).Preconnected ∧ ∀ u v, (cycleGraph 11).dist u v = elevenDistance u v := by
  apply soltesDistance
  · decide
  · decide
  · decide

private theorem deletionCertificate (x : Fin 11) :
    (deleteVertices (cycleGraph 11) {x}).Preconnected ∧
      ∀ u v, (deleteVertices (cycleGraph 11) {x}).dist u v = deletedDistance x u v := by
  apply soltesDistance
  · exact (by decide : ∀ (x : Fin 11) u v, deletedDistance x u v = 0 ↔ u = v) x
  · exact (by decide : ∀ (x : Fin 11) u v z, (cycleGraph 11).Adj u.val v.val →
        deletedDistance x u z ≤ deletedDistance x v z + 1) x
  · exact (by decide : ∀ (x : Fin 11) u z, u ≠ z →
        ∃ v, (cycleGraph 11).Adj u.val v.val ∧
          deletedDistance x u z = deletedDistance x v z + 1) x

theorem wishpool_solution : wishpool_target_prop := by
  change hasSoltesProperty (cycleGraph 11)
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  intro x
  have hremaining : ∀ x : Fin 11, Nonempty {v : Fin 11 // v ∉ ({x} : Finset (Fin 11))} := by
    intro a
    refine ⟨⟨a + 1, ?_⟩⟩
    simp
  have hconnected : (deleteVertices (cycleGraph 11) {x}).Connected :=
    { preconnected := (deletionCertificate x).1, nonempty := hremaining x }
  refine And.intro hconnected ?_
  simp only [doubledWiener, cycleCertificate.2, (deletionCertificate x).2]
  exact (by decide : ∀ x : Fin 11, (∑ u, ∑ z, deletedDistance x u z) =
    (∑ u, ∑ z, elevenDistance u z)) x
