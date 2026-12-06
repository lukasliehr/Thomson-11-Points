module

public import N11.Structure.Reflection
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm

/-!
# The Thomson problem for 11 points: the symmetry group of the minimizer

Let `X` be a configuration within `10⁻¹⁰` of the candidate that the two reflections of
`N11/Structure/Statement.lean` map to itself; the minimizer is such a configuration. This file shows that `X` has
no further symmetries (`symmetry_cases`): a linear map `T` of `ℝ³` that preserves the inner product and permutes
the points of `X` is the identity, one of the two reflections, or their product. So the symmetry group of the
minimizer is the group `C2v` of order four.

**The proof.** Let `σ` be the relabelling of the points by `T`, so `T (X i) = X (σ i)`.

* `T` maps the plane of a face to the plane of a face (`isFace_map`), so `σ` maps the vertices of a face to the
  vertices of a face. The faces of `X` are the triangles of `faces` (`isFace_iff`); `FaceSet a b c` says that the
  labels `a`, `b`, `c` are the vertices of one of them, in some order.
* A relabelling `σ` with this property is the identity, `sigA`, `sigB` or `sigA * sigB` (`perm_cases`). Indeed,
  the point `0` is the only one with six neighbours, so `σ 0 = 0`. The points `2` and `9` are the only neighbours
  `y` of `0` such that the two further neighbours of `0` next to `y` have a common neighbour other than `0` and `y`
  at `y`, so `σ 2` is `2` or `9`, and `σ 7` is one of the two neighbours of `0` next to `σ 2`. These are four cases,
  one for each of the four relabellings. After the composition with that relabelling, `σ` fixes `0`, `2`, `7`.
  Such a relabelling is the identity (`perm_eq_one_of_fix`): every edge lies in two faces, so the third vertex
  of the second face at an edge is fixed if the three vertices of the first face are (`third_vertex`), and this
  reaches all points.
* `T` and the map of the case agree on the points of `X`. Both are linear, and the vectors from `X 0` to `X 1`,
  `X 2`, `X 3` are linearly independent, so the two maps agree everywhere (`agree_of_basis`).
-/

@[expose] public section

namespace N11.Structure

open Finset

/-! ## The faces as sets of labels -/

/-- The triple `(a, b, c)` is in the list `faces`. -/
def inFaces (a b c : Fin 11) : Bool := faces.contains (a, b, c)

theorem inFaces_iff : ∀ a b c : Fin 11, inFaces a b c = true ↔ (a, b, c) ∈ faces := by decide +kernel

/-- The labels `a`, `b`, `c` are the vertices of a face of the minimizer, in some order. -/
def FaceSet (a b c : Fin 11) : Prop :=
  (inFaces a b c || inFaces a c b || inFaces b a c || inFaces b c a || inFaces c a b || inFaces c b a) = true

instance (a b c : Fin 11) : Decidable (FaceSet a b c) :=
  inferInstanceAs (Decidable
    ((inFaces a b c || inFaces a c b || inFaces b a c || inFaces b c a || inFaces c a b || inFaces c b a) = true))

theorem faceSet_iff (a b c : Fin 11) : FaceSet a b c ↔
    (a, b, c) ∈ faces ∨ (a, c, b) ∈ faces ∨ (b, a, c) ∈ faces ∨ (b, c, a) ∈ faces ∨ (c, a, b) ∈ faces ∨
      (c, b, a) ∈ faces := by
  unfold FaceSet
  simp only [Bool.or_eq_true, inFaces_iff, or_assoc]

/-- The triangles of `faces` have their vertices in increasing order. -/
theorem faces_sorted : ∀ a b c : Fin 11, (a, b, c) ∈ faces → a < b ∧ b < c := by decide +kernel

theorem faceSet_distinct : ∀ a b c : Fin 11, FaceSet a b c → a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide +kernel

theorem isFace_swap12 {x : Fin 11 → Fin 3 → ℝ} {a b c : Fin 11} (h : IsFace x a b c) : IsFace x b a c := by
  obtain ⟨n, h0, ha, hb, hc, hq⟩ := h
  exact ⟨n, h0, hb, ha, hc, fun q h1 h2 h3 => hq q h2 h1 h3⟩

theorem isFace_swap23 {x : Fin 11 → Fin 3 → ℝ} {a b c : Fin 11} (h : IsFace x a b c) : IsFace x a c b := by
  obtain ⟨n, h0, ha, hb, hc, hq⟩ := h
  exact ⟨n, h0, ha, hc, hb, fun q h1 h2 h3 => hq q h1 h3 h2⟩

/-- The vertices of a face of a configuration near the candidate, in any order, are those of a triangle of
`faces`. -/
theorem faceSet_of_isFace {x : Fin 11 → Fin 3 → ℝ} (hx : Near x) {a b c : Fin 11} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (h : IsFace x a b c) : FaceSet a b c := by
  rw [faceSet_iff]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact Or.inl ((isFace_iff hx h1 h3).mp h)
  · exact Or.inr (Or.inl ((isFace_iff hx h2 h3).mp (isFace_swap23 h)))
  · exact absurd (lt_trans (lt_trans h2 h1) h3) (lt_irrefl _)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((isFace_iff hx h2 h1).mp (isFace_swap12 (isFace_swap23 h)))))))
  · exact Or.inr (Or.inr (Or.inl ((isFace_iff hx h1 h2).mp (isFace_swap12 h))))
  · exact absurd (lt_trans (lt_trans h1 h2) h3) (lt_irrefl _)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ((isFace_iff hx h3 h2).mp (isFace_swap23 (isFace_swap12 h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ((isFace_iff hx h3 h1).mp (isFace_swap12 (isFace_swap23 (isFace_swap12 h))))))))

/-- The points with the labels of a triangle of `faces`, in any order, span a face of a configuration near the
candidate. -/
theorem isFace_of_faceSet {x : Fin 11 → Fin 3 → ℝ} (hx : Near x) {a b c : Fin 11} (h : FaceSet a b c) :
    IsFace x a b c := by
  rcases (faceSet_iff a b c).mp h with h | h | h | h | h | h
  · obtain ⟨h1, h2⟩ := faces_sorted _ _ _ h
    exact (isFace_iff hx h1 h2).mpr h
  · obtain ⟨h1, h2⟩ := faces_sorted _ _ _ h
    exact isFace_swap23 ((isFace_iff hx h1 h2).mpr h)
  · obtain ⟨h1, h2⟩ := faces_sorted _ _ _ h
    exact isFace_swap12 ((isFace_iff hx h1 h2).mpr h)
  · obtain ⟨h1, h2⟩ := faces_sorted _ _ _ h
    exact isFace_swap12 (isFace_swap23 ((isFace_iff hx h1 h2).mpr h))
  · obtain ⟨h1, h2⟩ := faces_sorted _ _ _ h
    exact isFace_swap23 (isFace_swap12 ((isFace_iff hx h1 h2).mpr h))
  · obtain ⟨h1, h2⟩ := faces_sorted _ _ _ h
    exact isFace_swap12 (isFace_swap23 (isFace_swap12 ((isFace_iff hx h1 h2).mpr h)))

/-! ## The relabellings that map faces to faces -/

/-- The neighbours of a point: the points with which it lies in a face. -/
def nbrs (v : Fin 11) : Finset (Fin 11) := Finset.univ.filter fun w => ∃ c : Fin 11, FaceSet v w c

/-- The third vertex of the second face at an edge: if a relabelling that maps faces to faces fixes the vertices
`a`, `b`, `c` of a face, and `d` is the only further point that lies in a face with `a` and `b`, then it fixes
`d`. -/
theorem third_vertex {ρ : Equiv.Perm (Fin 11)} (h : ∀ a b c, FaceSet a b c → FaceSet (ρ a) (ρ b) (ρ c))
    {a b c d : Fin 11} (ha : ρ a = a) (hb : ρ b = b) (hc : ρ c = c) (hd : FaceSet a b d) (hcd : c ≠ d)
    (hu : ∀ w : Fin 11, FaceSet a b w → w = c ∨ w = d) : ρ d = d := by
  have h1 := h a b d hd
  rw [ha, hb] at h1
  rcases hu _ h1 with e | e
  · exact absurd (ρ.injective (e.trans hc.symm)).symm hcd
  · exact e

/-- **A relabelling that maps faces to faces and fixes the points `0`, `2`, `7` is the identity.** -/
theorem perm_eq_one_of_fix (ρ : Equiv.Perm (Fin 11)) (h : ∀ a b c, FaceSet a b c → FaceSet (ρ a) (ρ b) (ρ c))
    (h0 : ρ 0 = 0) (h2 : ρ 2 = 2) (h7 : ρ 7 = 7) : ρ = 1 := by
  have h1 : ρ 1 = 1 := third_vertex h h0 h7 h2 (by decide +kernel) (by decide) (by decide +kernel)
  have h9 : ρ 9 = 9 := third_vertex h h0 h1 h7 (by decide +kernel) (by decide) (by decide +kernel)
  have h10 : ρ 10 = 10 := third_vertex h h0 h9 h1 (by decide +kernel) (by decide) (by decide +kernel)
  have h6 : ρ 6 = 6 := third_vertex h h0 h10 h9 (by decide +kernel) (by decide) (by decide +kernel)
  have h8 : ρ 8 = 8 := third_vertex h h2 h7 h0 (by decide +kernel) (by decide) (by decide +kernel)
  have h5 : ρ 5 = 5 := third_vertex h h1 h7 h0 (by decide +kernel) (by decide) (by decide +kernel)
  have h3 : ρ 3 = 3 := third_vertex h h1 h5 h7 (by decide +kernel) (by decide) (by decide +kernel)
  have h4 : ρ 4 = 4 := third_vertex h h3 h5 h1 (by decide +kernel) (by decide) (by decide +kernel)
  have hall : ∀ i : Fin 11, ρ i = i := by
    intro i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | 4 => exact h4
    | 5 => exact h5
    | 6 => exact h6
    | 7 => exact h7
    | 8 => exact h8
    | 9 => exact h9
    | 10 => exact h10
  exact Equiv.ext fun i => by
    rw [hall i]
    rfl

/-- The three relabellings of the symmetries map faces to faces. -/
theorem sigA_faceSet : ∀ a b c : Fin 11, FaceSet a b c → FaceSet (sigA a) (sigA b) (sigA c) := by decide +kernel

theorem sigB_faceSet : ∀ a b c : Fin 11, FaceSet a b c → FaceSet (sigB a) (sigB b) (sigB c) := by decide +kernel

theorem sigAB_faceSet :
    ∀ a b c : Fin 11, FaceSet a b c → FaceSet ((sigA * sigB) a) ((sigA * sigB) b) ((sigA * sigB) c) := by
  decide +kernel

/-- The point `0` is the only point with at least as many neighbours as the point `0`. -/
theorem nbrs_zero : ∀ v : Fin 11, (nbrs 0).card ≤ (nbrs v).card → v = 0 := by decide +kernel

/-- The points `2` and `9` among the neighbours of the point `0`. -/
theorem two_or_nine : ∀ y z₁ z₂ w : Fin 11, FaceSet 0 y z₁ → FaceSet 0 y z₂ → z₁ ≠ z₂ → FaceSet y z₁ w →
    FaceSet y z₂ w → w ≠ 0 → y = 2 ∨ y = 9 := by
  decide +kernel

/-- **The relabellings that map faces to faces** are the identity, `sigA`, `sigB` and `sigA * sigB`. -/
theorem perm_cases (σ : Equiv.Perm (Fin 11)) (h : ∀ a b c, FaceSet a b c → FaceSet (σ a) (σ b) (σ c)) :
    σ = 1 ∨ σ = sigA ∨ σ = sigB ∨ σ = sigA * sigB := by
  -- the point `0`
  have hsub : (nbrs 0).image σ ⊆ nbrs (σ 0) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ c, h 0 w c hc⟩
  have hcard : (nbrs 0).card ≤ (nbrs (σ 0)).card := by
    rw [← Finset.card_image_of_injective (nbrs 0) σ.injective]
    exact Finset.card_le_card hsub
  have h0 : σ 0 = 0 := nbrs_zero _ hcard
  -- the points `2` and `7`
  have f27 := h 0 2 7 (by decide +kernel)
  have f26 := h 0 2 6 (by decide +kernel)
  have f278 := h 2 7 8 (by decide +kernel)
  have f268 := h 2 6 8 (by decide +kernel)
  rw [h0] at f27 f26
  have h67 : σ 7 ≠ σ 6 := fun e => absurd (σ.injective e) (by decide)
  have h80 : σ 8 ≠ 0 := fun e => absurd (σ.injective (e.trans h0.symm)) (by decide)
  have h2 : σ 2 = 2 ∨ σ 2 = 9 := two_or_nine _ _ _ _ f27 f26 h67 f278 f268 h80
  -- the composition with a relabelling `τ` of the list that agrees with `σ` at `2` and `7`
  have fin : ∀ τ : Equiv.Perm (Fin 11), (∀ a b c, FaceSet a b c → FaceSet (τ a) (τ b) (τ c)) → τ * τ = 1 →
      τ 0 = 0 → τ (σ 2) = 2 → τ (σ 7) = 7 → σ = τ := by
    intro τ hτ hinv t0 t2 t7
    have hρ : τ * σ = 1 := perm_eq_one_of_fix (τ * σ) (fun a b c hF => hτ _ _ _ (h a b c hF))
      (by rw [Equiv.Perm.mul_apply, h0, t0]) (by rw [Equiv.Perm.mul_apply, t2])
      (by rw [Equiv.Perm.mul_apply, t7])
    calc σ = (τ * τ) * σ := by rw [hinv, one_mul]
      _ = τ * (τ * σ) := mul_assoc _ _ _
      _ = τ := by rw [hρ, mul_one]
  rcases h2 with e2 | e2
  · rw [e2] at f27
    rcases (by decide +kernel : ∀ z : Fin 11, FaceSet 0 2 z → z = 6 ∨ z = 7) _ f27 with e7 | e7
    · right; right; left
      exact fin sigB sigB_faceSet (by decide +kernel) (by decide) (by rw [e2]; decide) (by rw [e7]; decide)
    · left
      exact fin 1 (fun a b c hF => hF) (one_mul 1) rfl (by rw [e2]; rfl) (by rw [e7]; rfl)
  · rw [e2] at f27
    rcases (by decide +kernel : ∀ z : Fin 11, FaceSet 0 9 z → z = 1 ∨ z = 10) _ f27 with e7 | e7
    · right; left
      exact fin sigA sigA_faceSet (by decide +kernel) (by decide) (by rw [e2]; decide) (by rw [e7]; decide)
    · right; right; right
      exact fin (sigA * sigB) sigAB_faceSet (by decide +kernel) (by decide) (by rw [e2]; decide)
        (by rw [e7]; decide)

/-! ## Maps that preserve the inner product and permute the points -/

/-- **A map that preserves the inner product and permutes the points maps faces to faces.** -/
theorem isFace_map {x : Fin 11 → Fin 3 → ℝ} {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hdot : ∀ v w, ∑ k, T v k * T w k = ∑ k, v k * w k) {σ : Equiv.Perm (Fin 11)} (h : ∀ i, T (x i) = x (σ i))
    {a b c : Fin 11} (hF : IsFace x a b c) : IsFace x (σ a) (σ b) (σ c) := by
  obtain ⟨n, h0, ha, hb, hc, hq⟩ := hF
  have key : ∀ i, ∑ k, T n k * x (σ i) k = ∑ k, n k * x i k := fun i => by rw [← h i, hdot]
  refine ⟨T n, h0, by rw [key, ha], by rw [key, hb], by rw [key, hc], fun q h1 h2 h3 => ?_⟩
  have hlt := hq (σ.symm q) (fun e => h1 (by rw [← e, σ.apply_symm_apply]))
    (fun e => h2 (by rw [← e, σ.apply_symm_apply])) (fun e => h3 (by rw [← e, σ.apply_symm_apply]))
  rw [← key, σ.apply_symm_apply] at hlt
  exact hlt

theorem reflect_add (n u v : Fin 3 → ℝ) : reflect n (u + v) = reflect n u + reflect n v := by
  funext k
  simp only [reflect_apply, Pi.add_apply, Fin.sum_univ_three]
  ring

theorem reflect_smul (n : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) : reflect n (c • v) = c • reflect n v := by
  funext k
  simp only [reflect_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

/-- Two linear maps that agree at two vectors agree at their difference. -/
theorem agree_sub {T M : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (Tadd : ∀ u v, T (u + v) = T u + T v)
    (Tsmul : ∀ (c : ℝ) v, T (c • v) = c • T v) (Madd : ∀ u v, M (u + v) = M u + M v)
    (Msmul : ∀ (c : ℝ) v, M (c • v) = c • M v) {u v : Fin 3 → ℝ} (hu : T u = M u) (hv : T v = M v) :
    T (u - v) = M (u - v) := by
  have e : u - v = u + (-1 : ℝ) • v := by
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, Tadd, Tsmul, Madd, Msmul, hu, hv]

/-- **Two linear maps that agree at three linearly independent vectors are equal.** -/
theorem agree_of_basis {T M : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (Tadd : ∀ u v, T (u + v) = T u + T v)
    (Tsmul : ∀ (c : ℝ) v, T (c • v) = c • T v) (Madd : ∀ u v, M (u + v) = M u + M v)
    (Msmul : ∀ (c : ℝ) v, M (c • v) = c • M v) {e₁ e₂ e₃ : Fin 3 → ℝ} (h₁ : T e₁ = M e₁) (h₂ : T e₂ = M e₂)
    (h₃ : T e₃ = M e₃) (hD : det3 e₁ e₂ e₃ ≠ 0) (v : Fin 3 → ℝ) : T v = M v := by
  have cv : det3 e₁ e₂ e₃ • v = det3 v e₂ e₃ • e₁ + det3 e₁ v e₃ • e₂ + det3 e₁ e₂ v • e₃ := by
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact cramer e₁ e₂ e₃ v k
  have hT := congrArg T cv
  have hM := congrArg M cv
  rw [Tsmul, Tadd, Tadd, Tsmul, Tsmul, Tsmul, h₁, h₂, h₃] at hT
  rw [Msmul, Madd, Madd, Msmul, Msmul, Msmul] at hM
  have hTM : det3 e₁ e₂ e₃ • T v = det3 e₁ e₂ e₃ • M v := hT.trans hM.symm
  funext k
  have hk := congrFun hTM k
  simp only [Pi.smul_apply, smul_eq_mul] at hk
  exact mul_left_cancel₀ hD hk

/-- **The symmetries of the minimizer.** Let `X` be a configuration near the candidate that the two reflections
map to itself. A linear map `T` that preserves the inner product and permutes the points of `X` is the identity,
one of the two reflections, or their product. -/
theorem symmetry_cases {X : Fin 11 → Fin 3 → ℝ} (hnear : Near X)
    (rA : ∀ i, X (sigA i) = reflect (X 1 - X 7) (X i)) (rB : ∀ i, X (sigB i) = reflect (X 1 - X 10) (X i))
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (Tadd : ∀ u v, T (u + v) = T u + T v)
    (Tsmul : ∀ (c : ℝ) v, T (c • v) = c • T v) (hdot : ∀ v w, ∑ k, T v k * T w k = ∑ k, v k * w k)
    {σ : Equiv.Perm (Fin 11)} (h : ∀ i, T (X i) = X (σ i)) :
    (∀ v, T v = v) ∨ (∀ v, T v = reflect (X 1 - X 7) v) ∨ (∀ v, T v = reflect (X 1 - X 10) v) ∨
      ∀ v, T v = reflect (X 1 - X 7) (reflect (X 1 - X 10) v) := by
  -- the relabelling maps faces to faces
  have hσ : ∀ a b c, FaceSet a b c → FaceSet (σ a) (σ b) (σ c) := by
    intro a b c hF
    obtain ⟨hab, hac, hbc⟩ := faceSet_distinct a b c hF
    exact faceSet_of_isFace hnear (σ.injective.ne hab) (σ.injective.ne hac) (σ.injective.ne hbc)
      (isFace_map hdot h (isFace_of_faceSet hnear hF))
  -- three linearly independent vectors
  have hD : det3 (X 1 - X 0) (X 2 - X 0) (X 3 - X 0) ≠ 0 :=
    ne_of_lt (orient_neg hnear (a := 0) (b := 1) (c := 2) (q := 3) (by decide +kernel))
  -- a linear map that agrees with `T` at the points agrees with `T`
  have ext : ∀ M : (Fin 3 → ℝ) → (Fin 3 → ℝ), (∀ u v, M (u + v) = M u + M v) →
      (∀ (c : ℝ) v, M (c • v) = c • M v) → (∀ i, T (X i) = M (X i)) → ∀ v, T v = M v :=
    fun M Madd Msmul hM v => agree_of_basis Tadd Tsmul Madd Msmul
      (agree_sub Tadd Tsmul Madd Msmul (hM 1) (hM 0)) (agree_sub Tadd Tsmul Madd Msmul (hM 2) (hM 0))
      (agree_sub Tadd Tsmul Madd Msmul (hM 3) (hM 0)) hD v
  rcases perm_cases σ hσ with e | e | e | e
  · left
    exact ext (fun v => v) (fun _ _ => rfl) (fun _ _ => rfl) fun i => by
      rw [h i, e]
      rfl
  · right; left
    exact ext (reflect (X 1 - X 7)) (reflect_add _) (reflect_smul _) fun i => by rw [h i, e, rA i]
  · right; right; left
    exact ext (reflect (X 1 - X 10)) (reflect_add _) (reflect_smul _) fun i => by rw [h i, e, rB i]
  · right; right; right
    exact ext (fun v => reflect (X 1 - X 7) (reflect (X 1 - X 10) v))
      (fun u v => by rw [reflect_add, reflect_add]) (fun c v => by rw [reflect_smul, reflect_smul])
      fun i => by rw [h i, e, Equiv.Perm.mul_apply, rA, rB]

/-- A map that preserves the inner product is injective. -/
theorem eq_of_map_eq {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hdot : ∀ v w, ∑ k, T v k * T w k = ∑ k, v k * w k)
    {u v : Fin 3 → ℝ} (h : T u = T v) : u = v := by
  have e : ∑ k, (fun k => u k - v k) k * (fun k => u k - v k) k = 0 := by
    have h1 := hdot u u
    have h2 := hdot u v
    have h3 := hdot v v
    rw [h] at h1 h2
    simp only [Fin.sum_univ_three] at h1 h2 h3 ⊢
    linear_combination -h1 + 2 * h2 - h3
  funext k
  have hk : u k - v k = 0 := eq_zero_of_sum_sq e k
  linarith

/-- **The symmetry group of the minimizer.** Let `X` be a configuration of distinct points near the candidate that
the two reflections map to itself. A linear map `T` that preserves the inner product and maps every point of `X`
to a point of `X` is the identity, one of the two reflections, or their product. -/
theorem symmetry_group {X : Fin 11 → Fin 3 → ℝ} (hnear : Near X) (hinj : Function.Injective X)
    (rA : ∀ i, X (sigA i) = reflect (X 1 - X 7) (X i)) (rB : ∀ i, X (sigB i) = reflect (X 1 - X 10) (X i))
    {T : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (Tadd : ∀ u v, T (u + v) = T u + T v)
    (Tsmul : ∀ (c : ℝ) v, T (c • v) = c • T v) (hdot : ∀ v w, ∑ k, T v k * T w k = ∑ k, v k * w k)
    (h : ∀ i, ∃ j, T (X i) = X j) :
    (∀ v, T v = v) ∨ (∀ v, T v = reflect (X 1 - X 7) v) ∨ (∀ v, T v = reflect (X 1 - X 10) v) ∨
      ∀ v, T v = reflect (X 1 - X 7) (reflect (X 1 - X 10) v) := by
  choose f hf using h
  have finj : Function.Injective f := fun i j hij => hinj (eq_of_map_eq hdot (by rw [hf i, hf j, hij]))
  exact symmetry_cases hnear rA rB Tadd Tsmul hdot
    (σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp finj)) hf

end N11.Structure
