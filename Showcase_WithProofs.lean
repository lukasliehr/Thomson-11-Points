import Mathlib
import Certificates.Theorem.T6A
import N11.Structure.Main

/-!
# The Thomson problem for 11 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 11`: a minimizer exists, it is unique up to orthogonal
transformations and relabelling of the points, and its coordinates are given up to `10⁻¹⁰`
(`thomson_11_points`). The minimizer is an edge-contracted icosahedron, and reflections in two
orthogonal planes map it to itself (`thomson_11_structure`, `faces_eq_edge_contracted_icosahedron`).

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
-/

noncomputable section

namespace Thomson11

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eleven distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 11 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 55 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 11 → Point) : ℝ :=
  ∑ i : Fin 11, ∑ j : Fin 11 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 11)` is the type of the permutations of the
labels `0, …, 10`. -/
def Congruent (Y Z : Fin 11 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 11)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 11 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## The coordinates of the minimizer -/

/-- Eleven points with explicit decimal coordinates, which approximate the minimizer. The
coordinates are exact rational numbers, not floating-point numbers.
Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₀]` is the
family with the entries `x₀, …, x₁₀`. -/
def X₀ : Fin 11 → Point :=
  ![!₂[ 0.313620689025589,  0.319317483958265,  0.894247397454238],
    !₂[ 0.122131934022939, -0.879707882375786,  0.459562653375714],
    !₂[ 0.836384234608648,  0.540732019932700,  0.089834819071496],
    !₂[-0.829513636587083, -0.542301295299786, -0.133478207330809],
    !₂[-0.566960498580477,  0.239819275605855, -0.788062502659060],
    !₂[ 0.061432238616290, -0.754530255111397, -0.653383634766071],
    !₂[-0.016529763516812,  0.987228274258469, -0.158452205483935],
    !₂[ 0.892049358244038, -0.450479658797258,  0.036276982596482],
    !₂[ 0.482848954144595,  0.189339586942292, -0.854989712393075],
    !₂[-0.513162273240149, -0.211638860342633,  0.831789320751279],
    !₂[-0.786447187737911,  0.558000050679941,  0.264833465295296]]

/-! ## The main theorem -/

/-! ## Translation to the coordinates of the proof

The proof in `LeanCode` describes a configuration by its coordinates `Fin 11 → Fin 3 → ℝ` and an
orthogonal transformation by its matrix. The lemmas of this section translate its statements to
the definitions above. -/

/-- The coordinates of a configuration. -/
private def coords (Y : Fin 11 → Point) : Fin 11 → Fin 3 → ℝ := N11.Analytic.ofE Y

private theorem toE_coords (Y : Fin 11 → Point) : N11.Analytic.toE (coords Y) = Y :=
  N11.Analytic.toE_ofE Y

private theorem isConfiguration_toE {x : Fin 11 → Fin 3 → ℝ} (hs : N11.OnSphere x)
    (hi : Function.Injective x) : IsConfiguration (N11.Analytic.toE x) :=
  ⟨N11.Analytic.norm_toE x hs, N11.Analytic.injective_toE x hi⟩

private theorem coords_of_isConfiguration {Y : Fin 11 → Point} (h : IsConfiguration Y) :
    N11.OnSphere (coords Y) ∧ Function.Injective (coords Y) := by
  refine ⟨N11.Analytic.onSphere_of_norm _ (by rw [toE_coords]; exact h.1), fun i j hij => h.2 ?_⟩
  rw [← toE_coords Y]
  unfold N11.Analytic.toE
  rw [hij]

private theorem E_toE (x : Fin 11 → Fin 3 → ℝ) : E (N11.Analytic.toE x) = N11.energy x :=
  N11.Analytic.circ_energy_toE x

private theorem E_eq (Y : Fin 11 → Point) : E Y = N11.energy (coords Y) := by
  rw [← E_toE, toE_coords]

/-- The table `X₀` is the candidate of the proof. -/
private theorem X₀_eq (i : Fin 11) (k : Fin 3) : X₀ i k = N11.Xdec i k := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N11.Xdec, N11.XdecZ]

/-- The orthogonal transformation with a given orthogonal matrix. -/
private def isometryOfMatrix (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometry.toLinearIsometryEquiv
    ⟨Matrix.toEuclideanLin U, fun v => by
      have h := N11.Analytic.dot_mulVec U hU v.ofLp v.ofLp
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simpa [sq] using h⟩ rfl

private theorem isometryOfMatrix_apply (U : Matrix (Fin 3) (Fin 3) ℝ)
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : Point) :
    isometryOfMatrix U hU v = WithLp.toLp 2 (U.mulVec v.ofLp) := rfl

private theorem congruent_of_coords {x : Fin 11 → Fin 3 → ℝ} {Y : Fin 11 → Point}
    (h : N11.Congruent x (coords Y)) : Congruent Y (N11.Analytic.toE x) := by
  obtain ⟨U, hU, σ, hY⟩ := h
  refine ⟨isometryOfMatrix U hU, σ, fun i => ?_⟩
  rw [isometryOfMatrix_apply]
  exact congrArg (WithLp.toLp 2) (hY i)

/-- Congruent configurations have the same energy. -/
private theorem E_eq_of_congruent {Y Z : Fin 11 → Point} (h : Congruent Y Z) : E Y = E Z := by
  obtain ⟨U, σ, hY⟩ := h
  have hd : ∀ i j, ‖Y i - Y j‖ = ‖Z (σ i) - Z (σ j)‖ := fun i j => by
    rw [hY i, hY j, ← map_sub, LinearIsometryEquiv.norm_map]
  simp only [E, hd]
  exact N11.Analytic.pairsum_comp_perm (fun i j => 1 / ‖Z i - Z j‖)
    (fun i j => by rw [norm_sub_rev]) (fun i => by simp) σ

/-- **The Thomson problem for 11 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 11 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X` by an orthogonal
  transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹⁰`.
  Here `i` runs through the labels `0, …, 10` of the points and `k` through the coordinates
  `0, 1, 2`.
* The minimal energy `E(X)` lies in the interval `(40.59644951, 40.59645051]`. -/
theorem thomson_11_points :
    ∃ X : Fin 11 → Point,
      IsUniqueMinimizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      40.59644951 < E X ∧ E X ≤ 40.59645051 := by
  -- The theorem in the coordinates of the proof (`Certificates/Theorem/T6A.lean`), for a
  -- configuration `x` with coordinates `Fin 11 → Fin 3 → ℝ`.
  obtain ⟨x, hs, hi, hdec, hlo, hhi, hmin⟩ : N11.Thomson11 := N11.T6A.thomson11
  refine ⟨N11.Analytic.toE x, ⟨isConfiguration_toE hs hi, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_⟩
  · -- minimality and the case of equality
    obtain ⟨hYs, hYi⟩ := coords_of_isConfiguration hY
    obtain ⟨hle, heq⟩ := hmin (coords Y) hYs hYi
    rw [E_toE, E_eq Y]
    refine ⟨hle, fun h => congruent_of_coords (heq h), fun h => ?_⟩
    rw [← E_eq Y, ← E_toE]
    exact E_eq_of_congruent h
  · -- the coordinates
    rw [X₀_eq]
    exact hdec i k
  · -- the lower bound of the minimal energy
    rw [E_toE]
    norm_num at hlo ⊢
    exact hlo
  · -- the upper bound of the minimal energy
    rw [E_toE]
    norm_num at hhi ⊢
    exact hhi

/-! ## The shape and the symmetry of the minimizer -/

/-- **A face of the convex hull of a configuration.** The points `X a`, `X b`, `X c` lie in a plane
`{y | ⟪n, y⟫ = h}`, and all other points of the configuration lie strictly on one side of it. -/
def IsFace (X : Fin 11 → Point) (a b c : Fin 11) : Prop :=
  ∃ (n : Point) (h : ℝ), inner ℝ n (X a) = h ∧ inner ℝ n (X b) = h ∧ inner ℝ n (X c) = h ∧
    ∀ q, q ≠ a → q ≠ b → q ≠ c → inner ℝ n (X q) < h

/-- The 18 faces of the minimizer, each with its vertices in increasing order. -/
def faces : List (Fin 11 × Fin 11 × Fin 11) :=
  [(0, 1, 7), (0, 1, 9), (0, 2, 6), (0, 2, 7), (0, 6, 10), (0, 9, 10),
    (1, 3, 5), (1, 3, 9), (1, 5, 7), (2, 6, 8), (2, 7, 8), (3, 4, 5),
    (3, 4, 10), (3, 9, 10), (4, 5, 8), (4, 6, 8), (4, 6, 10), (5, 7, 8)]

/-- The 20 faces of the icosahedron: the vertex `0` lies above the pentagon `1, 2, 3, 4, 5`, the
vertex `11` below the pentagon `6, 7, 8, 9, 10`, and ten triangles join the two pentagons. -/
def icosahedronFaces : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
    (1, 6, 7), (1, 2, 7), (2, 7, 8), (2, 3, 8), (3, 8, 9),
    (3, 4, 9), (4, 9, 10), (4, 5, 10), (5, 10, 6), (5, 1, 6),
    (11, 6, 7), (11, 7, 8), (11, 8, 9), (11, 9, 10), (11, 10, 6)]

/-- The contraction of the edge `{0, 1}` of the icosahedron: the labels of the points of the
minimizer at the vertices of the icosahedron. The ends `0` and `1` of the edge have the same
label. -/
def icosahedronLabel : Fin 12 → Fin 11 := ![0, 0, 2, 6, 10, 9, 1, 7, 8, 4, 3, 5]

/-- The relabelling of the points by the first reflection: it exchanges `1, 7` and `2, 9` and `3, 8`
and `6, 10`, and it fixes `0, 4, 5`. -/
def σA : Equiv.Perm (Fin 11) := Equiv.swap 1 7 * Equiv.swap 2 9 * Equiv.swap 3 8 * Equiv.swap 6 10

/-- The relabelling of the points by the second reflection: it exchanges `1, 10` and `4, 5` and
`6, 7`, and it fixes `0, 2, 3, 8, 9`. -/
def σB : Equiv.Perm (Fin 11) := Equiv.swap 1 10 * Equiv.swap 4 5 * Equiv.swap 6 7

/-! ## Translation of the shape and the symmetry -/

private theorem inner_toE_right (n : Point) (x : Fin 11 → Fin 3 → ℝ) (i : Fin 11) :
    inner ℝ n (N11.Analytic.toE x i) = ∑ k, n k * x i k := by
  unfold N11.Analytic.toE
  simp [PiLp.inner_apply, mul_comm]

private theorem isFace_toE (x : Fin 11 → Fin 3 → ℝ) (a b c : Fin 11) :
    IsFace (N11.Analytic.toE x) a b c ↔ N11.IsFace x a b c := by
  constructor
  · rintro ⟨n, h, ha, hb, hc, hq⟩
    refine ⟨fun k => n k, h, ?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
    · rw [← ha, inner_toE_right]
    · rw [← hb, inner_toE_right]
    · rw [← hc, inner_toE_right]
    · have := hq q h1 h2 h3
      rw [inner_toE_right] at this
      exact this
  · rintro ⟨n, h, ha, hb, hc, hq⟩
    refine ⟨WithLp.toLp 2 n, h, ?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
    · rw [inner_toE_right]
      exact ha
    · rw [inner_toE_right]
      exact hb
    · rw [inner_toE_right]
      exact hc
    · rw [inner_toE_right]
      exact hq q h1 h2 h3

/-- The inner product of two points with given coordinates. -/
private theorem inner_toLp (v w : Fin 3 → ℝ) :
    inner ℝ (WithLp.toLp 2 v : Point) (WithLp.toLp 2 w) = ∑ k, v k * w k := by
  simp [PiLp.inner_apply, mul_comm]

/-- The reflection in the plane orthogonal to `n`, in coordinates. -/
private theorem reflection_toLp (n v : Fin 3 → ℝ) :
    (ℝ ∙ (WithLp.toLp 2 n : Point))ᗮ.reflection (WithLp.toLp 2 v) =
      WithLp.toLp 2 (N11.reflect n v) := by
  have hS : inner ℝ (WithLp.toLp 2 n : Point) (WithLp.toLp 2 v) = ∑ l, n l * v l := by
    simp [PiLp.inner_apply, mul_comm]
  have hN : ‖(WithLp.toLp 2 n : Point)‖ ^ 2 = ∑ l, n l * n l := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun l _ => by
      show n l ^ 2 = n l * n l
      ring
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext k
  simp only [RCLike.ofReal_real_eq_id, id_eq, hS, hN]
  simp only [N11.reflect, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    nsmul_eq_mul]
  push_cast
  ring

/-- **The shape and the symmetry of the minimizer.** There is a configuration `X` with the
properties of `thomson_11_points` (it is the minimizer, unique up to orthogonal transformations and
relabelling, its coordinates agree with the table `X₀` up to `10⁻¹⁰`, and its energy lies in
`(40.59644951, 40.59645051]`) and with the following further properties.

* The convex hull of `X` has exactly 18 faces, the triangles of the list `faces`: for labels
  `a < b < c` the points `X a`, `X b`, `X c` span a face if and only if `(a, b, c)` is in the list.
  By `faces_eq_edge_contracted_icosahedron` these are the faces of an icosahedron in which one edge
  is contracted.
* The reflection in the plane through the origin that is orthogonal to `X 1 - X 7` maps the point
  `X i` to the point `X (σA i)`, and the reflection in the plane orthogonal to `X 1 - X 10` maps
  `X i` to `X (σB i)`. Here `(ℝ ∙ v)ᗮ` is the plane orthogonal to the vector `v`.
* The two planes are orthogonal. So the two reflections commute, and their product is the rotation
  by 180 degrees about the line in which the planes meet; this line passes through the point `X 0`.
* There are no further symmetries: an orthogonal transformation `U` that maps every point of `X` to
  a point of `X` is the identity, one of the two reflections, or their product. So the symmetry
  group of `X` is the group `C2v` of order four. Here `U.trans V` is the transformation `U` followed
  by `V`. -/
theorem thomson_11_structure :
    ∃ X : Fin 11 → Point,
      IsUniqueMinimizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 10) ∧
      40.59644951 < E X ∧ E X ≤ 40.59645051 ∧
      (∀ a b c, a < b → b < c → (IsFace X a b c ↔ (a, b, c) ∈ faces)) ∧
      (∀ i, (ℝ ∙ (X 1 - X 7))ᗮ.reflection (X i) = X (σA i)) ∧
      (∀ i, (ℝ ∙ (X 1 - X 10))ᗮ.reflection (X i) = X (σB i)) ∧
      inner ℝ (X 1 - X 7) (X 1 - X 10) = 0 ∧
      ∀ U : Point ≃ₗᵢ[ℝ] Point, (∀ i, ∃ j, U (X i) = X j) →
        U = LinearIsometryEquiv.refl ℝ Point ∨ U = (ℝ ∙ (X 1 - X 7))ᗮ.reflection ∨
          U = (ℝ ∙ (X 1 - X 10))ᗮ.reflection ∨
            U = ((ℝ ∙ (X 1 - X 10))ᗮ.reflection).trans (ℝ ∙ (X 1 - X 7))ᗮ.reflection := by
  -- The shape and the symmetry in the coordinates of the proof
  -- (`LeanCode/N11/Structure/Main.lean`), from the computational statements that
  -- `Certificates/Theorem/T6A.lean` uses for the theorem in coordinates.
  obtain ⟨x, ⟨hs, hi, hdec, hlo, hhi, hmin⟩, hfaces, hA, hB, hperp, -⟩ : N11.Thomson11Structure :=
    N11.thomson11_structure_of N11L.g7 N11.T6A.consts_ok N11.T6A.route_hyp N11.T6A.link_le
      ⟨N11U.xt, N11RG.nonempty⟩ N11.T6A.dec_ok
  refine ⟨N11.Analytic.toE x, ⟨isConfiguration_toE hs hi, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_,
    fun a b c hab hbc => ?_, fun i => ?_, fun i => ?_, ?_, fun U hU => ?_⟩
  · -- minimality and the case of equality
    obtain ⟨hYs, hYi⟩ := coords_of_isConfiguration hY
    obtain ⟨hle, heq⟩ := hmin (coords Y) hYs hYi
    rw [E_toE, E_eq Y]
    refine ⟨hle, fun h => congruent_of_coords (heq h), fun h => ?_⟩
    rw [← E_eq Y, ← E_toE]
    exact E_eq_of_congruent h
  · -- the coordinates
    rw [X₀_eq]
    exact hdec i k
  · -- the lower bound of the minimal energy
    rw [E_toE]
    norm_num at hlo ⊢
    exact hlo
  · -- the upper bound of the minimal energy
    rw [E_toE]
    norm_num at hhi ⊢
    exact hhi
  · -- the faces
    rw [isFace_toE]
    exact hfaces a b c hab hbc
  · -- the first reflection
    have e : N11.Analytic.toE x 1 - N11.Analytic.toE x 7 = WithLp.toLp 2 (x 1 - x 7) := rfl
    rw [e]
    exact (reflection_toLp (x 1 - x 7) (x i)).trans (congrArg (WithLp.toLp 2) (hA i).symm)
  · -- the second reflection
    have e : N11.Analytic.toE x 1 - N11.Analytic.toE x 10 = WithLp.toLp 2 (x 1 - x 10) := rfl
    rw [e]
    exact (reflection_toLp (x 1 - x 10) (x i)).trans (congrArg (WithLp.toLp 2) (hB i).symm)
  · -- the two planes are orthogonal
    have e : N11.Analytic.toE x 1 - N11.Analytic.toE x 10 = WithLp.toLp 2 (x 1 - x 10) := rfl
    have e' : N11.Analytic.toE x 1 - N11.Analytic.toE x 7 = WithLp.toLp 2 (x 1 - x 7) := rfl
    rw [e, e']
    have hS : inner ℝ (WithLp.toLp 2 (x 1 - x 7) : Point) (WithLp.toLp 2 (x 1 - x 10))
        = ∑ k, (x 1 k - x 7 k) * (x 1 k - x 10 k) := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hS]
    exact hperp
  · -- there are no further symmetries; the transformation `U` in coordinates
    obtain ⟨T, hT⟩ :
        ∃ T : (Fin 3 → ℝ) → (Fin 3 → ℝ), ∀ v, WithLp.toLp 2 (T v) = U (WithLp.toLp 2 v) :=
      ⟨fun v => (U (WithLp.toLp 2 v)).ofLp, fun v => rfl⟩
    have Tadd : ∀ u v, T (u + v) = T u + T v := fun u v => WithLp.toLp_injective 2 (by
      rw [hT, WithLp.toLp_add, map_add, WithLp.toLp_add, hT, hT])
    have Tsmul : ∀ (c : ℝ) v, T (c • v) = c • T v := fun c v => WithLp.toLp_injective 2 (by
      rw [hT, WithLp.toLp_smul, map_smul, WithLp.toLp_smul, hT])
    have hdot : ∀ v w, ∑ k, T v k * T w k = ∑ k, v k * w k := fun v w => by
      rw [← inner_toLp (T v) (T w), ← inner_toLp v w, hT, hT]
      exact U.inner_map_map (WithLp.toLp 2 v) (WithLp.toLp 2 w)
    have hpts : ∀ i, ∃ j, T (x i) = x j := fun i => by
      obtain ⟨j, hj⟩ := hU i
      refine ⟨j, WithLp.toLp_injective 2 ?_⟩
      rw [hT]
      exact hj
    have eA : N11.Analytic.toE x 1 - N11.Analytic.toE x 7 = WithLp.toLp 2 (x 1 - x 7) := rfl
    have eB : N11.Analytic.toE x 1 - N11.Analytic.toE x 10 = WithLp.toLp 2 (x 1 - x 10) := rfl
    rw [eA, eB]
    rcases N11.Structure.symmetry_group (X := x) hdec hi hA hB Tadd Tsmul hdot hpts with
      h | h | h | h
    · left
      refine LinearIsometryEquiv.ext fun p => ?_
      obtain ⟨v, rfl⟩ : ∃ v, p = WithLp.toLp 2 v := ⟨p.ofLp, rfl⟩
      exact (hT v).symm.trans (congrArg (WithLp.toLp 2) (h v))
    · right; left
      refine LinearIsometryEquiv.ext fun p => ?_
      obtain ⟨v, rfl⟩ : ∃ v, p = WithLp.toLp 2 v := ⟨p.ofLp, rfl⟩
      rw [reflection_toLp (x 1 - x 7) v]
      exact (hT v).symm.trans (congrArg (WithLp.toLp 2) (h v))
    · right; right; left
      refine LinearIsometryEquiv.ext fun p => ?_
      obtain ⟨v, rfl⟩ : ∃ v, p = WithLp.toLp 2 v := ⟨p.ofLp, rfl⟩
      rw [reflection_toLp (x 1 - x 10) v]
      exact (hT v).symm.trans (congrArg (WithLp.toLp 2) (h v))
    · right; right; right
      refine LinearIsometryEquiv.ext fun p => ?_
      obtain ⟨v, rfl⟩ : ∃ v, p = WithLp.toLp 2 v := ⟨p.ofLp, rfl⟩
      rw [LinearIsometryEquiv.trans_apply, reflection_toLp (x 1 - x 10) v,
        reflection_toLp (x 1 - x 7)]
      exact (hT v).symm.trans (congrArg (WithLp.toLp 2) (h v))

/-- **The faces of the minimizer are those of an icosahedron in which one edge is contracted.** The
labelling `icosahedronLabel` gives the two ends `0` and `1` of an edge of the icosahedron the same
label, and otherwise it is a bijection of the vertices of the icosahedron with the labels of the
points. A triangle of labels `a < b < c` is a face of the minimizer if and only if it is the image
of a face of the icosahedron. -/
theorem faces_eq_edge_contracted_icosahedron :
    (0, 1, 2) ∈ icosahedronFaces ∧
    (∀ v w : Fin 12, icosahedronLabel v = icosahedronLabel w →
      v = w ∨ (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0)) ∧
    (∀ a : Fin 11, ∃ v : Fin 12, icosahedronLabel v = a) ∧
    ∀ a b c : Fin 11, a < b → b < c →
      ((a, b, c) ∈ faces ↔
        ∃ f ∈ icosahedronFaces,
          ({icosahedronLabel f.1, icosahedronLabel f.2.1, icosahedronLabel f.2.2} : Finset (Fin 11))
            = {a, b, c}) :=
  N11.Structure.faces_eq_contracted_icosahedron

end Thomson11

/-- info: 'Thomson11.thomson_11_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson11.thomson_11_points

/-- info: 'Thomson11.thomson_11_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson11.thomson_11_structure

/--
info: 'Thomson11.faces_eq_edge_contracted_icosahedron' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Thomson11.faces_eq_edge_contracted_icosahedron
