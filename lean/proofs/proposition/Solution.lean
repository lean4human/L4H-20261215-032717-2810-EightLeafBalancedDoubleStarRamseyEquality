import Target

/-!
A three-colouring of K18 with no copy of D(8,8) whose edges omit a colour.

Vertex `x` of `Fin 18` has base `x % 14`. Two vertices with the same base get
colour 0. Otherwise the edge takes the colour of the two bases in the
fourteen-vertex colouring `witnessTable` of the trureturing module
`D5/S3/Combinatorics/Graph/BalancedDoubleStars/SixLeafWitness.lean`
(Apache-2.0, commit 1c00a7cd62354874251d1caf1812b7e169b7e0b3). This is the
blow-up colouring of `BlowupLowerBound.lean` in the same directory, taken at
eighteen vertices.

In each colour class every two vertices joined by an edge of another colour
have a common neighbour. A copy omitting colour `c` joins its two centres by
an edge of another colour. Their common `c`-neighbour is neither a centre nor
a leaf, because each leaf meets its centre by an edge of another colour. A
copy has eighteen vertices, so it uses every vertex and no such copy exists.
-/

/-- Rows of the fourteen-vertex colouring from trureturing `SixLeafWitness`. -/
def DS8.table : List (List (Fin 3)) :=
  [[0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2],
   [0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 1, 1, 1, 2],
   [0, 0, 0, 2, 2, 0, 1, 1, 2, 1, 0, 1, 2, 0],
   [0, 0, 2, 0, 2, 0, 1, 2, 0, 1, 2, 0, 1, 1],
   [0, 0, 2, 2, 0, 1, 0, 0, 1, 1, 1, 2, 0, 2],
   [1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 2, 2, 2, 2],
   [1, 2, 1, 1, 0, 0, 0, 2, 2, 0, 1, 0, 2, 2],
   [1, 2, 1, 2, 0, 1, 2, 0, 0, 0, 0, 2, 1, 1],
   [1, 2, 2, 0, 1, 0, 2, 0, 0, 2, 2, 1, 0, 1],
   [2, 0, 1, 1, 1, 1, 0, 0, 2, 0, 2, 2, 1, 0],
   [2, 1, 0, 2, 1, 2, 1, 0, 2, 2, 0, 0, 0, 1],
   [2, 1, 1, 0, 2, 2, 0, 2, 1, 2, 0, 0, 1, 0],
   [2, 1, 2, 1, 0, 2, 2, 1, 0, 1, 0, 1, 0, 0],
   [2, 2, 0, 1, 2, 2, 2, 1, 1, 0, 1, 0, 0, 0]]

/-- The colour of the edge between two vertices of `Fin 18`. -/
def DS8.col (x y : Fin 18) : Fin 3 :=
  if x.val % 14 = y.val % 14 then 0
  else (DS8.table.getD (x.val % 14) []).getD (y.val % 14) 0

theorem DS8.col_comm : ∀ x y : Fin 18, DS8.col x y = DS8.col y x := by
  decide

/-- The colouring of the complete graph on `Fin 18`. -/
def DS8.colouring : SimpleGraph.TopEdgeLabeling (Fin 18) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun x y _ => DS8.col x y) (fun x y _ => DS8.col_comm y x)

theorem DS8.adj_iff (c : Fin 3) (x y : Fin 18) :
    (DS8.colouring.labelGraph c).Adj x y ↔ x ≠ y ∧ DS8.col x y = c := by
  rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
  exact ⟨fun ⟨h, hc⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ => ⟨h, hc⟩⟩

/-- Every pair whose edge avoids colour `c` has a common `c`-neighbour. -/
theorem DS8.two_step : ∀ (c : Fin 3) (x y : Fin 18), x ≠ y → DS8.col x y ≠ c →
    ∃ z : Fin 18, z ≠ x ∧ z ≠ y ∧ DS8.col x z = c ∧ DS8.col y z = c := by
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨c, f, hf⟩ := h DS8.colouring
  have avoid : ∀ u v, u ≠ v → ¬ (DS8.colouring.labelGraph c).Adj (f u) (f v) →
      DS8.col (f u) (f v) ≠ c := fun u v huv hnot hc =>
    hnot ((DS8.adj_iff c _ _).mpr ⟨fun he => huv (f.injective he), hc⟩)
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩).2
  have hne : f (Sum.inl false) ≠ f (Sum.inl true) := fun he =>
    Bool.false_ne_true (Sum.inl_injective (f.injective he))
  have hcentre := avoid _ _ (fun he => hne (congrArg f he))
    (hf (Sum.inl false) (Sum.inl true) Bool.false_ne_true)
  obtain ⟨z, hzx, hzy, hxz, hyz⟩ :=
    DS8.two_step c (f (Sum.inl false)) (f (Sum.inl true)) hne hcentre
  obtain ⟨u, hu⟩ := hsurj z
  rcases u with (b | (j | j))
  · cases b
    · exact hzx hu.symm
    · exact hzy hu.symm
  · have hleaf := avoid (Sum.inl false) (Sum.inr (Sum.inl j)) Sum.inl_ne_inr
      (hf (Sum.inl false) (Sum.inr (Sum.inl j)) rfl)
    rw [hu] at hleaf
    exact hleaf hxz
  · have hleaf := avoid (Sum.inl true) (Sum.inr (Sum.inr j)) Sum.inl_ne_inr
      (hf (Sum.inl true) (Sum.inr (Sum.inr j)) rfl)
    rw [hu] at hleaf
    exact hleaf hyz
