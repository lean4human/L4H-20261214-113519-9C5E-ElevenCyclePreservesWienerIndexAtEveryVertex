import Target

open SimpleGraph

private theorem certifiedDistances {V : Type*} (G : SimpleGraph V) [Nonempty V]
    (d : V → V → ℕ)
    (zero : ∀ u v, d u v = 0 ↔ u = v)
    (step : ∀ u v w, G.Adj u v → d u w ≤ d v w + 1)
    (descend : ∀ u w, u ≠ w → ∃ v, G.Adj u v ∧ d u w = d v w + 1) :
    G.Connected ∧ ∀ u w, G.dist u w = d u w := by
  have lower : ∀ {u v} (p : G.Walk u v) (w : V), d u w ≤ p.length + d v w := by
    intro u v p
    induction p with
    | nil => simp
    | @cons u v x edge tail ih =>
      intro w
      have h := step u v w edge
      have ht := ih w
      simp only [Walk.length_cons]
      omega
  have upper (u w : V) : ∃ p : G.Walk u w, p.length = d u w := by
    generalize he : d u w = n
    induction n generalizing u with
    | zero =>
      obtain rfl := (zero u w).mp he
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      have hne : u ≠ w := by
        rintro rfl
        have := (zero u u).mpr rfl
        omega
      obtain ⟨v, edge, h⟩ := descend u w hne
      obtain ⟨p, hp⟩ := ih v (by omega)
      exact ⟨.cons edge p, by simp [hp]⟩
  have conn : G.Connected := ⟨fun u w => by
    obtain ⟨p, _⟩ := upper u w
    exact ⟨p⟩⟩
  refine ⟨conn, fun u w => le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := upper u w
    rw [← hp]
    exact G.dist_le p
  · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist u w
    simpa [hp, (zero w w).mpr rfl] using lower p w

private def pathDistance (u v : Fin 10) : ℕ :=
  max u.val v.val - min u.val v.val

private def cycleDistance (u v : Fin 11) : ℕ :=
  let gap := max u.val v.val - min u.val v.val
  min gap (11 - gap)

private theorem cycleDistances :
    (cycleGraph 11).Connected ∧ ∀ u w, (cycleGraph 11).dist u w = cycleDistance u w := by
  apply certifiedDistances
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem pathDistances :
    (pathGraph 10).Connected ∧ ∀ u w, (pathGraph 10).dist u w = pathDistance u w := by
  apply certifiedDistances
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def after (gone : Fin 11) (i : Fin 10) : Fin 11 :=
  gone + (Fin.castSucc i + 1)

private theorem after_ne : ∀ gone i, after gone i ≠ gone := by decide +kernel
private theorem after_inj : ∀ gone i j, after gone i = after gone j → i = j := by decide +kernel
private theorem after_surj : ∀ gone v, v ≠ gone → ∃ i, after gone i = v := by decide +kernel
private theorem after_edges : ∀ gone i j,
    (cycleGraph 11).Adj (after gone i) (after gone j) ↔ (pathGraph 10).Adj i j := by
  decide +kernel

private noncomputable def deletionIso (gone : Fin 11) :
    pathGraph 10 ≃g deleteVertices (cycleGraph 11) {gone} where
  toEquiv := Equiv.ofBijective
    (fun i => ⟨after gone i, by simpa using after_ne gone i⟩)
    ⟨fun i j h => after_inj gone i j (congrArg Subtype.val h),
     fun v => by
       obtain ⟨i, hi⟩ := after_surj gone v.val (by simpa using v.property)
       exact ⟨i, Subtype.ext hi⟩⟩
  map_rel_iff' := after_edges gone _ _

private theorem mappedDistanceBound {A B : Type*} {J : SimpleGraph A} {K : SimpleGraph B}
    (f : J →g K) (hc : J.Connected) (a b : A) :
    K.dist (f a) (f b) ≤ J.dist a b := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  simpa [hp] using (K.dist_le (p.map f))

private theorem doubledWiener_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (conn : G.Connected) :
    doubledWiener G = doubledWiener H := by
  have same (v w : V) : G.dist v w = H.dist (e v) (e w) := by
    apply le_antisymm
    · simpa using mappedDistanceBound e.symm.toHom (e.connected_iff.mp conn) (e v) (e w)
    · exact mappedDistanceBound e.toHom conn v w
  unfold doubledWiener
  exact Fintype.sum_equiv e.toEquiv _ _ fun v =>
    Fintype.sum_equiv e.toEquiv _ _ fun w => same v w

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨cycleDistances.1, fun gone => ⟨?_, ?_⟩⟩
  · exact (deletionIso gone).connected_iff.mp pathDistances.1
  · rw [← doubledWiener_iso (deletionIso gone) pathDistances.1]
    unfold doubledWiener
    simp only [pathDistances.2, cycleDistances.2]
    decide +kernel
