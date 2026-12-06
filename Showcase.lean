import Mathlib

/-!
# The Thomson problem for 11 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 11`: a minimizer exists, it is unique up to orthogonal
transformations and relabelling of the points, and its coordinates are given up to `10⁻¹⁰`
(`thomson_11_points`). The minimizer is an edge-contracted icosahedron, and reflections in two
orthogonal planes map it to itself (`thomson_11_structure`, `faces_eq_edge_contracted_icosahedron`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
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
  sorry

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
  sorry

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
            = {a, b, c}) := by
  sorry

end Thomson11
