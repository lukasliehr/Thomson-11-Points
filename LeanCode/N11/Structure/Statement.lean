module

public import N11.Statement

/-!
# The Thomson problem for 11 points: the shape and the symmetry of the minimizer, statement

This file contains the statement about the shape and the symmetry of the minimizer and nothing else. It uses the
definitions of `N11/Statement.lean` and Mathlib.

**The shape.** Three points `X a`, `X b`, `X c` of a configuration span a *face* of its convex hull if a plane
contains them and all other points of the configuration lie strictly on one side of that plane (`IsFace`). The
convex hull of the minimizer has exactly 18 faces, the triangles of the list `faces`. This list is the list of the
faces of an icosahedron in which one edge is contracted (`faces_eq_contracted_icosahedron` in
`N11/Structure/Shape.lean`): the minimizer is an *edge-contracted icosahedron*, with 11 vertices, 27 edges and 18
triangular faces.

**The symmetry.** The minimizer is mapped to itself by the reflections in two planes through the centre of the
sphere. The first plane is orthogonal to `X 1 - X 7`, and its reflection maps the point `X i` to `X (sigA i)`; the
second plane is orthogonal to `X 1 - X 10`, and its reflection maps `X i` to `X (sigB i)`. The two planes are
orthogonal to each other. So the product of the two reflections is the rotation by 180 degrees about the line in
which the planes meet, which passes through the point `X 0`. There are no further symmetries: an orthogonal map
that maps every point of the minimizer to a point of the minimizer is the identity, one of the two reflections, or
their product. So the symmetry group of the minimizer is the group `C2v` of order four.

The labels of the points are those of the candidate `Xdec`: the point `0` lies on the axis, the points `4, 5` lie in
the first plane, the points `2, 3, 8, 9` in the second one, and the points `1, 6, 7, 10` are the corners of a
rectangle.

**The theorem** (`Thomson11Structure`). There is a configuration `X` with the properties of `Thomson11` (it is a
minimizer within `10⁻¹⁰` of the candidate, unique up to orthogonal maps and relabelling) whose faces are the
triangles of `faces`, which the two reflections map to itself, and which has no further symmetries. Its proof is
`N11.thomson11_structure_of` in `N11/Structure/Main.lean`, and `Showcase_WithProofs.lean` restates the theorem for
points of the Euclidean space.
-/

@[expose] public section

namespace N11

/-- **A face of the convex hull.** The points `x a`, `x b`, `x c` lie in a plane `{y | <n, y> = h}`, and all other
points of the configuration lie strictly on one side of it. -/
def IsFace (x : Fin 11 → Fin 3 → ℝ) (a b c : Fin 11) : Prop :=
  ∃ (n : Fin 3 → ℝ) (h : ℝ), ∑ k, n k * x a k = h ∧ ∑ k, n k * x b k = h ∧ ∑ k, n k * x c k = h ∧
    ∀ q, q ≠ a → q ≠ b → q ≠ c → ∑ k, n k * x q k < h

/-- **The 18 faces of the minimizer**, each with its vertices in increasing order. -/
def faces : List (Fin 11 × Fin 11 × Fin 11) :=
  [(0, 1, 7), (0, 1, 9), (0, 2, 6), (0, 2, 7), (0, 6, 10), (0, 9, 10), (1, 3, 5), (1, 3, 9), (1, 5, 7),
    (2, 6, 8), (2, 7, 8), (3, 4, 5), (3, 4, 10), (3, 9, 10), (4, 5, 8), (4, 6, 8), (4, 6, 10), (5, 7, 8)]

/-- **The 20 faces of the icosahedron.** The vertex `0` lies above the pentagon `1, 2, 3, 4, 5`, the vertex `11`
below the pentagon `6, 7, 8, 9, 10`, and ten triangles join the two pentagons. -/
def icoFaces : List (Fin 12 × Fin 12 × Fin 12) :=
  [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 1),
    (1, 6, 7), (1, 2, 7), (2, 7, 8), (2, 3, 8), (3, 8, 9), (3, 4, 9), (4, 9, 10), (4, 5, 10), (5, 10, 6), (5, 1, 6),
    (11, 6, 7), (11, 7, 8), (11, 8, 9), (11, 9, 10), (11, 10, 6)]

/-- **The contraction of the edge `{0, 1}` of the icosahedron**: the labels of the points of the minimizer at the
vertices of the icosahedron. The two ends `0` and `1` of the edge have the same label, and the other vertices have
the ten other labels. -/
def icoLabel : Fin 12 → Fin 11 := ![0, 0, 2, 6, 10, 9, 1, 7, 8, 4, 3, 5]

/-- The relabelling of the points by the reflection in the first plane: it exchanges `1, 7` and `2, 9` and `3, 8`
and `6, 10`, and it fixes `0, 4, 5`. -/
def sigA : Equiv.Perm (Fin 11) := Equiv.swap 1 7 * Equiv.swap 2 9 * Equiv.swap 3 8 * Equiv.swap 6 10

/-- The relabelling of the points by the reflection in the second plane: it exchanges `1, 10` and `4, 5` and
`6, 7`, and it fixes `0, 2, 3, 8, 9`. -/
def sigB : Equiv.Perm (Fin 11) := Equiv.swap 1 10 * Equiv.swap 4 5 * Equiv.swap 6 7

/-- **The reflection** of the vector `v` in the plane through the origin that is orthogonal to `n`. -/
noncomputable def reflect (n v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => v k - 2 * (∑ l, n l * v l) / (∑ l, n l * n l) * n k

/-- **The shape and the symmetry of the minimizer for 11 points**, as a proposition: there is a configuration `X`
with the properties of `Thomson11` such that the faces of its convex hull are the 18 triangles of `faces`, the
reflections in the planes orthogonal to `X 1 - X 7` and to `X 1 - X 10` map `X i` to `X (sigA i)` and to
`X (sigB i)`, the two planes are orthogonal, and an orthogonal map that maps every point of `X` to a point of `X`
is the identity, one of the two reflections, or their product. -/
def Thomson11Structure : Prop :=
  ∃ X : Fin 11 → Fin 3 → ℝ,
    (OnSphere X ∧ Function.Injective X ∧ (∀ i k, |X i k - Xdec i k| ≤ 1 / 10 ^ 10) ∧
      (4059644951 : ℝ) / 10 ^ 8 < energy X ∧ energy X ≤ 4059645051 / 10 ^ 8 ∧
        ∀ x : Fin 11 → Fin 3 → ℝ, OnSphere x → Function.Injective x →
          energy X ≤ energy x ∧ (energy x = energy X → Congruent X x)) ∧
      (∀ a b c : Fin 11, a < b → b < c → (IsFace X a b c ↔ (a, b, c) ∈ faces)) ∧
        (∀ i, X (sigA i) = reflect (X 1 - X 7) (X i)) ∧ (∀ i, X (sigB i) = reflect (X 1 - X 10) (X i)) ∧
          ∑ k, (X 1 k - X 7 k) * (X 1 k - X 10 k) = 0 ∧
            ∀ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, (∀ i, ∃ j, U.mulVec (X i) = X j) →
              (∀ v, U.mulVec v = v) ∨ (∀ v, U.mulVec v = reflect (X 1 - X 7) v) ∨
                (∀ v, U.mulVec v = reflect (X 1 - X 10) v) ∨
                  ∀ v, U.mulVec v = reflect (X 1 - X 7) (reflect (X 1 - X 10) v)

end N11
