module

public import N11.Structure.Statement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The Thomson problem for 11 points: the shape of the minimizer

Let `x` be a configuration of eleven points of `ℝ³` whose coordinates differ from those of the candidate `Xdec` by at
most `10⁻¹⁰` (`Near x`). The minimizer of the theorem is such a configuration. This file determines the faces of the
convex hull of `x` (`isFace_iff`): they are the 18 triangles of the list `faces`, and this list is the list of the
faces of an icosahedron in which one edge is contracted (`faces_eq_contracted_icosahedron`). The file uses the
table `Xdec` and Mathlib only; it does not use the certificates.

**The proof.** For points `a, b, c, q` let `orient x a b c q` be the determinant of the vectors from `x a` to `x b`,
`x c`, `x q`; its sign tells on which side of the plane through `x a`, `x b`, `x c` the point `x q` lies.

* For the candidate the determinant is an integer in units of `10⁻⁴⁵` (`orientZ`, `orient_Xdec`), and the kernel
  evaluates it (`faces_table`): for each of the 18 triangles of `faces` all other points lie on one side, with
  `|orient| ≥ 1/10`; for each of the 147 other triangles there are two points on different sides, with
  `|orient| ≥ 1/10`.
* A change of the coordinates by `10⁻¹⁰` changes a determinant by at most `10⁻⁷` (`orient_near`), so the
  determinants of `x` have the same signs (`orient_pos`, `orient_neg`).
* If all other points lie on one side, the vector product of two edges is the normal of a plane as in the definition
  of a face (`isFace_of_neg`, `isFace_of_pos`). If two points lie on different sides, no such plane exists
  (`not_isFace_of_split`): for a normal `n` that is orthogonal to the two edges,
  `det(u, v, w) |n|² = <n, w> det(n, u, v)` (`det3_mul_sum_sq`), so `<n, w>` has different signs for the two points.
-/

@[expose] public section

namespace N11.Structure

open Finset

/-! ## Determinants and vector products -/

/-- The determinant of three vectors of `ℝ³`. -/
def det3 (u v w : Fin 3 → ℝ) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The vector product of two vectors of `ℝ³`. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ := fun k =>
  match k with
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

theorem cross_zero (u v : Fin 3 → ℝ) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

theorem cross_one (u v : Fin 3 → ℝ) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

theorem cross_two (u v : Fin 3 → ℝ) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- The inner product of the vector product of `u` and `v` with `w` is the determinant. -/
theorem sum_cross (u v w : Fin 3 → ℝ) : ∑ k, cross u v k * w k = det3 u v w := by
  rw [Fin.sum_univ_three, cross_zero, cross_one, cross_two]
  unfold det3
  ring

theorem det3_swap (u v w : Fin 3 → ℝ) : det3 v u w = -det3 u v w := by
  unfold det3
  ring

theorem det3_self_left (u v : Fin 3 → ℝ) : det3 u v u = 0 := by
  unfold det3
  ring

theorem det3_self_right (u v : Fin 3 → ℝ) : det3 u v v = 0 := by
  unfold det3
  ring

/-- The difference of two determinants, one argument at a time. -/
theorem det3_sub (u v w u' v' w' : Fin 3 → ℝ) :
    det3 u v w - det3 u' v' w'
      = det3 (fun k => u k - u' k) v w + det3 u' (fun k => v k - v' k) w
        + det3 u' v' (fun k => w k - w' k) := by
  unfold det3
  ring

/-- A determinant is at most six times the product of the bounds of the coordinates of its vectors. -/
theorem abs_det3_le {u v w : Fin 3 → ℝ} {A B C : ℝ} (hu : ∀ k, |u k| ≤ A) (hv : ∀ k, |v k| ≤ B)
    (hw : ∀ k, |w k| ≤ C) : |det3 u v w| ≤ 6 * (A * B * C) := by
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (hu 0)
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hv 0)
  have h : ∀ i j k, |u i * v j * w k| ≤ A * B * C := fun i j k => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (hu i) (hv j) (abs_nonneg _) hA) (hw k) (abs_nonneg _) (mul_nonneg hA hB)
  have e : det3 u v w = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0
      + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
    unfold det3
    ring
  have h1 := abs_le.mp (h 0 1 2)
  have h2 := abs_le.mp (h 0 2 1)
  have h3 := abs_le.mp (h 1 0 2)
  have h4 := abs_le.mp (h 1 2 0)
  have h5 := abs_le.mp (h 2 0 1)
  have h6 := abs_le.mp (h 2 1 0)
  rw [e, abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

/-- **The determinant and a fourth vector.** For a vector `n` that is orthogonal to `u` and `v` this is
`det(u, v, w) |n|² = <n, w> det(n, u, v)`. -/
theorem det3_mul_sum_sq (n u v w : Fin 3 → ℝ) :
    det3 u v w * ∑ k, n k * n k
      = (∑ k, n k * u k) * det3 n v w + (∑ k, n k * v k) * det3 n w u + (∑ k, n k * w k) * det3 n u v := by
  simp only [Fin.sum_univ_three, det3]
  ring

/-- A vector with `<n, n> = 0` is zero. -/
theorem eq_zero_of_sum_sq {n : Fin 3 → ℝ} (h : ∑ k, n k * n k = 0) (k : Fin 3) : n k = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (n k))).mp h k (Finset.mem_univ k)
  exact mul_self_eq_zero.mp h1

/-! ## The side of a point with respect to a plane through three points -/

/-- The vector from the point `a` to the point `b`. -/
def edge (x : Fin 11 → Fin 3 → ℝ) (a b : Fin 11) : Fin 3 → ℝ := fun k => x b k - x a k

/-- **The side of the point `q`** with respect to the plane through the points `a`, `b`, `c`: the determinant of
the vectors from `a` to `b`, `c`, `q`. -/
def orient (x : Fin 11 → Fin 3 → ℝ) (a b c q : Fin 11) : ℝ := det3 (edge x a b) (edge x a c) (edge x a q)

theorem orient_self_a (x : Fin 11 → Fin 3 → ℝ) (a b c : Fin 11) : orient x a b c a = 0 := by
  simp only [orient, det3, edge]
  ring

theorem orient_self_b (x : Fin 11 → Fin 3 → ℝ) (a b c : Fin 11) : orient x a b c b = 0 :=
  det3_self_left _ _

theorem orient_self_c (x : Fin 11 → Fin 3 → ℝ) (a b c : Fin 11) : orient x a b c c = 0 :=
  det3_self_right _ _

/-- The inner product with a vector from the point `a`, from the inner products with the points. -/
theorem sum_mul_edge (n : Fin 3 → ℝ) (x : Fin 11 → Fin 3 → ℝ) (a q : Fin 11) :
    ∑ k, n k * edge x a q k = ∑ k, n k * x q k - ∑ k, n k * x a k := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    unfold edge
    ring

/-! ## The candidate: integers -/

/-- The determinant of three integer vectors. -/
def det3Z (u v w : Fin 3 → ℤ) : ℤ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

/-- The side of the point `q` of the candidate with respect to the plane through its points `a`, `b`, `c`, in
units of `10⁻⁴⁵`. -/
def orientZ (a b c q : Fin 11) : ℤ :=
  det3Z (fun k => XdecZ b k - XdecZ a k) (fun k => XdecZ c k - XdecZ a k) (fun k => XdecZ q k - XdecZ a k)

theorem orient_Xdec (a b c q : Fin 11) : orient Xdec a b c q = (orientZ a b c q : ℝ) / 10 ^ 45 := by
  simp only [orient, orientZ, det3, det3Z, edge, Xdec]
  push_cast
  ring

/-- The coordinates of the candidate are at most `1` in absolute value. -/
theorem XdecZ_bound : ∀ (i : Fin 11) (k : Fin 3), |XdecZ i k| ≤ 10 ^ 15 := by decide +kernel

theorem abs_Xdec_le (i : Fin 11) (k : Fin 3) : |Xdec i k| ≤ 1 := by
  have h : ((|XdecZ i k| : ℤ) : ℝ) ≤ ((10 ^ 15 : ℤ) : ℝ) := Int.cast_le.mpr (XdecZ_bound i k)
  push_cast at h
  unfold Xdec
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 15), div_le_one (by positivity)]
  exact le_of_le_of_eq h (by norm_num)

/-- All other points of the candidate lie on the negative side of the plane through `a`, `b`, `c`, with a
determinant of at most `-1/10`. -/
def NegSide (a b c : Fin 11) : Prop := ∀ q : Fin 11, q = a ∨ q = b ∨ q = c ∨ orientZ a b c q ≤ -10 ^ 44

instance (a b c : Fin 11) : Decidable (NegSide a b c) :=
  inferInstanceAs (Decidable (∀ q : Fin 11, q = a ∨ q = b ∨ q = c ∨ orientZ a b c q ≤ -10 ^ 44))

/-- All other points of the candidate lie on the positive side of the plane through `a`, `b`, `c`, with a
determinant of at least `1/10`. -/
def PosSide (a b c : Fin 11) : Prop := ∀ q : Fin 11, q = a ∨ q = b ∨ q = c ∨ 10 ^ 44 ≤ orientZ a b c q

instance (a b c : Fin 11) : Decidable (PosSide a b c) :=
  inferInstanceAs (Decidable (∀ q : Fin 11, q = a ∨ q = b ∨ q = c ∨ 10 ^ 44 ≤ orientZ a b c q))

/-- Two points of the candidate lie on different sides of the plane through `a`, `b`, `c`, with determinants of
at least `1/10` in absolute value. -/
def Split (a b c : Fin 11) : Prop :=
  (∃ q : Fin 11, 10 ^ 44 ≤ orientZ a b c q) ∧ ∃ q : Fin 11, orientZ a b c q ≤ -10 ^ 44

instance (a b c : Fin 11) : Decidable (Split a b c) :=
  inferInstanceAs (Decidable ((∃ q : Fin 11, 10 ^ 44 ≤ orientZ a b c q) ∧ ∃ q : Fin 11, orientZ a b c q ≤ -10 ^ 44))

/-- **The sides of the points of the candidate.** For a triangle of `faces` all other points lie on one side of
its plane, and for every other triangle there are points on both sides; all determinants are at least `1/10` in
absolute value. -/
theorem faces_table : ∀ a b c : Fin 11, a < b → b < c →
    ((a, b, c) ∈ faces → NegSide a b c ∨ PosSide a b c) ∧ ((a, b, c) ∉ faces → Split a b c) := by
  decide +kernel

/-! ## Configurations near the candidate -/

/-- The coordinates of `x` differ from those of the candidate by at most `10⁻¹⁰`. -/
def Near (x : Fin 11 → Fin 3 → ℝ) : Prop := ∀ i k, |x i k - Xdec i k| ≤ 1 / 10 ^ 10

/-- **The determinants of a configuration near the candidate.** -/
theorem orient_near {x : Fin 11 → Fin 3 → ℝ} (hx : Near x) (a b c q : Fin 11) :
    |orient x a b c q - orient Xdec a b c q| ≤ 1 / 10 ^ 7 := by
  have hd : ∀ i j k, |edge x i j k - edge Xdec i j k| ≤ 2 / 10 ^ 10 := fun i j k => by
    have h1 := abs_le.mp (hx i k)
    have h2 := abs_le.mp (hx j k)
    unfold edge
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h0 : ∀ i j k, |edge Xdec i j k| ≤ 2 := fun i j k => by
    have h1 := abs_le.mp (abs_Xdec_le i k)
    have h2 := abs_le.mp (abs_Xdec_le j k)
    unfold edge
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have h3 : ∀ i j k, |edge x i j k| ≤ 3 := fun i j k => by
    have h1 := abs_le.mp (hd i j k)
    have h2 := abs_le.mp (h0 i j k)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have e : orient x a b c q - orient Xdec a b c q
      = det3 (fun k => edge x a b k - edge Xdec a b k) (edge x a c) (edge x a q)
        + det3 (edge Xdec a b) (fun k => edge x a c k - edge Xdec a c k) (edge x a q)
        + det3 (edge Xdec a b) (edge Xdec a c) (fun k => edge x a q k - edge Xdec a q k) :=
    det3_sub _ _ _ _ _ _
  have t1 := abs_det3_le (u := fun k => edge x a b k - edge Xdec a b k) (v := edge x a c) (w := edge x a q)
    (fun k => hd a b k) (fun k => h3 a c k) (fun k => h3 a q k)
  have t2 := abs_det3_le (u := edge Xdec a b) (v := fun k => edge x a c k - edge Xdec a c k) (w := edge x a q)
    (fun k => h0 a b k) (fun k => hd a c k) (fun k => h3 a q k)
  have t3 := abs_det3_le (u := edge Xdec a b) (v := edge Xdec a c) (w := fun k => edge x a q k - edge Xdec a q k)
    (fun k => h0 a b k) (fun k => h0 a c k) (fun k => hd a q k)
  rw [e]
  refine le_trans (abs_add_three _ _ _) ?_
  norm_num at t1 t2 t3 ⊢
  linarith

/-- A determinant that is at least `10⁻⁵` for the candidate is positive for a configuration near it. -/
theorem orient_pos {x : Fin 11 → Fin 3 → ℝ} (hx : Near x) {a b c q : Fin 11} (h : 10 ^ 40 ≤ orientZ a b c q) :
    0 < orient x a b c q := by
  have h1 := abs_le.mp (orient_near hx a b c q)
  have h2 : ((10 ^ 40 : ℤ) : ℝ) ≤ (orientZ a b c q : ℝ) := Int.cast_le.mpr h
  push_cast at h2
  have h3 : (1 : ℝ) / 10 ^ 5 ≤ orient Xdec a b c q := by
    rw [orient_Xdec, le_div_iff₀ (by positivity)]
    norm_num
    linarith
  have h4 : (1 : ℝ) / 10 ^ 7 < 1 / 10 ^ 5 := by norm_num
  linarith [h1.1]

/-- A determinant that is at most `-10⁻⁵` for the candidate is negative for a configuration near it. -/
theorem orient_neg {x : Fin 11 → Fin 3 → ℝ} (hx : Near x) {a b c q : Fin 11} (h : orientZ a b c q ≤ -10 ^ 40) :
    orient x a b c q < 0 := by
  have h1 := abs_le.mp (orient_near hx a b c q)
  have h2 : (orientZ a b c q : ℝ) ≤ ((-10 ^ 40 : ℤ) : ℝ) := Int.cast_le.mpr h
  push_cast at h2
  have h3 : orient Xdec a b c q ≤ -(1 / 10 ^ 5) := by
    rw [orient_Xdec, div_le_iff₀ (by positivity)]
    norm_num
    linarith
  have h4 : (1 : ℝ) / 10 ^ 7 < 1 / 10 ^ 5 := by norm_num
  linarith [h1.2]

/-! ## Faces -/

/-- If all other points lie on the negative side of the plane through `a`, `b`, `c`, the triangle is a face. -/
theorem isFace_of_neg {x : Fin 11 → Fin 3 → ℝ} {a b c : Fin 11}
    (h : ∀ q, q ≠ a → q ≠ b → q ≠ c → orient x a b c q < 0) : IsFace x a b c := by
  have key : ∀ q, ∑ k, cross (edge x a b) (edge x a c) k * x q k
      = ∑ k, cross (edge x a b) (edge x a c) k * x a k + orient x a b c q := by
    intro q
    have h1 := sum_mul_edge (cross (edge x a b) (edge x a c)) x a q
    rw [sum_cross] at h1
    unfold orient
    linarith
  refine ⟨cross (edge x a b) (edge x a c), ∑ k, cross (edge x a b) (edge x a c) k * x a k, rfl, ?_, ?_,
    fun q ha hb hc => ?_⟩
  · rw [key b, orient_self_b, add_zero]
  · rw [key c, orient_self_c, add_zero]
  · rw [key q]
    linarith [h q ha hb hc]

/-- If all other points lie on the positive side of the plane through `a`, `b`, `c`, the triangle is a face. -/
theorem isFace_of_pos {x : Fin 11 → Fin 3 → ℝ} {a b c : Fin 11}
    (h : ∀ q, q ≠ a → q ≠ b → q ≠ c → 0 < orient x a b c q) : IsFace x a b c := by
  have key : ∀ q, ∑ k, cross (edge x a c) (edge x a b) k * x q k
      = ∑ k, cross (edge x a c) (edge x a b) k * x a k - orient x a b c q := by
    intro q
    have h1 := sum_mul_edge (cross (edge x a c) (edge x a b)) x a q
    rw [sum_cross, det3_swap] at h1
    unfold orient
    linarith
  refine ⟨cross (edge x a c) (edge x a b), ∑ k, cross (edge x a c) (edge x a b) k * x a k, rfl, ?_, ?_,
    fun q ha hb hc => ?_⟩
  · rw [key b, orient_self_b, sub_zero]
  · rw [key c, orient_self_c, sub_zero]
  · rw [key q]
    linarith [h q ha hb hc]

/-- If two points lie on different sides of the plane through `a`, `b`, `c`, the triangle is not a face. -/
theorem not_isFace_of_split {x : Fin 11 → Fin 3 → ℝ} {a b c qp qm : Fin 11} (hp : 0 < orient x a b c qp)
    (hm : orient x a b c qm < 0) : ¬ IsFace x a b c := by
  rintro ⟨n, h, ha, hb, hc, hq⟩
  -- the two points are none of `a`, `b`, `c`
  have hpa : qp ≠ a := fun e => by rw [e, orient_self_a] at hp; exact lt_irrefl _ hp
  have hpb : qp ≠ b := fun e => by rw [e, orient_self_b] at hp; exact lt_irrefl _ hp
  have hpc : qp ≠ c := fun e => by rw [e, orient_self_c] at hp; exact lt_irrefl _ hp
  have hma : qm ≠ a := fun e => by rw [e, orient_self_a] at hm; exact lt_irrefl _ hm
  have hmb : qm ≠ b := fun e => by rw [e, orient_self_b] at hm; exact lt_irrefl _ hm
  have hmc : qm ≠ c := fun e => by rw [e, orient_self_c] at hm; exact lt_irrefl _ hm
  -- the normal is orthogonal to the two edges, and its inner products with the two points are negative
  have nu : ∑ k, n k * edge x a b k = 0 := by rw [sum_mul_edge, ha, hb, sub_self]
  have nv : ∑ k, n k * edge x a c k = 0 := by rw [sum_mul_edge, ha, hc, sub_self]
  have np : ∑ k, n k * edge x a qp k < 0 := by
    rw [sum_mul_edge, ha]
    linarith [hq qp hpa hpb hpc]
  have nm : ∑ k, n k * edge x a qm k < 0 := by
    rw [sum_mul_edge, ha]
    linarith [hq qm hma hmb hmc]
  have I1 : orient x a b c qp * ∑ k, n k * n k
      = (∑ k, n k * edge x a qp k) * det3 n (edge x a b) (edge x a c) := by
    have := det3_mul_sum_sq n (edge x a b) (edge x a c) (edge x a qp)
    rw [nu, nv, zero_mul, zero_mul, zero_add, zero_add] at this
    exact this
  have I2 : orient x a b c qm * ∑ k, n k * n k
      = (∑ k, n k * edge x a qm k) * det3 n (edge x a b) (edge x a c) := by
    have := det3_mul_sum_sq n (edge x a b) (edge x a c) (edge x a qm)
    rw [nu, nv, zero_mul, zero_mul, zero_add, zero_add] at this
    exact this
  have hN : 0 ≤ ∑ k, n k * n k := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rcases lt_trichotomy (det3 n (edge x a b) (edge x a c)) 0 with hD | hD | hD
  · have h1 : 0 < (∑ k, n k * edge x a qm k) * det3 n (edge x a b) (edge x a c) := mul_pos_of_neg_of_neg nm hD
    have h2 : orient x a b c qm * ∑ k, n k * n k ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hm.le, hN⟩)
    linarith
  · rw [hD, mul_zero] at I1
    have hN0 : ∑ k, n k * n k = 0 := by
      rcases mul_eq_zero.mp I1 with h0 | h0
      · exact absurd h0 (ne_of_gt hp)
      · exact h0
    have hz : ∑ k, n k * edge x a qp k = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [eq_zero_of_sum_sq hN0 k, zero_mul]
    linarith
  · have h1 : (∑ k, n k * edge x a qp k) * det3 n (edge x a b) (edge x a c) < 0 := mul_neg_of_neg_of_pos np hD
    have h2 : 0 ≤ orient x a b c qp * ∑ k, n k * n k := mul_nonneg hp.le hN
    linarith

/-- **The faces of a configuration near the candidate** are the 18 triangles of `faces`. -/
theorem isFace_iff {x : Fin 11 → Fin 3 → ℝ} (hx : Near x) {a b c : Fin 11} (hab : a < b) (hbc : b < c) :
    IsFace x a b c ↔ (a, b, c) ∈ faces := by
  obtain ⟨h1, h2⟩ := faces_table a b c hab hbc
  constructor
  · intro hF
    by_contra hn
    obtain ⟨⟨qp, hp⟩, ⟨qm, hm⟩⟩ := h2 hn
    exact not_isFace_of_split (orient_pos hx (le_trans (by norm_num) hp))
      (orient_neg hx (le_trans hm (by norm_num))) hF
  · intro hm
    rcases h1 hm with h | h
    · refine isFace_of_neg fun q ha hb hc => ?_
      rcases h q with e | e | e | e
      · exact absurd e ha
      · exact absurd e hb
      · exact absurd e hc
      · exact orient_neg hx (le_trans e (by norm_num))
    · refine isFace_of_pos fun q ha hb hc => ?_
      rcases h q with e | e | e | e
      · exact absurd e ha
      · exact absurd e hb
      · exact absurd e hc
      · exact orient_pos hx (le_trans (by norm_num) e)

/-! ## The edge-contracted icosahedron -/

/-- The triangle of the labels `a`, `b`, `c` is the image of a face of the icosahedron under the labelling. -/
def IsIcoImage (a b c : Fin 11) : Prop :=
  ∃ f ∈ icoFaces, ({icoLabel f.1, icoLabel f.2.1, icoLabel f.2.2} : Finset (Fin 11)) = {a, b, c}

instance (a b c : Fin 11) : Decidable (IsIcoImage a b c) :=
  inferInstanceAs (Decidable
    (∃ f ∈ icoFaces, ({icoLabel f.1, icoLabel f.2.1, icoLabel f.2.2} : Finset (Fin 11)) = {a, b, c}))

/-- Two vertices of the icosahedron with the same label are equal or the two ends `0`, `1` of the edge. -/
theorem icoLabel_inj :
    ∀ v w : Fin 12, icoLabel v = icoLabel w → v = w ∨ (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) := by
  decide +kernel

/-- Every label of a point is the label of a vertex of the icosahedron. -/
theorem icoLabel_surj : ∀ a : Fin 11, ∃ v : Fin 12, icoLabel v = a := by decide +kernel

theorem faces_iff_icoImage :
    ∀ a b c : Fin 11, a < b → b < c → ((a, b, c) ∈ faces ↔ IsIcoImage a b c) := by
  decide +kernel

/-- **The faces of the minimizer are those of an icosahedron in which one edge is contracted.** The labelling
`icoLabel` gives the two ends `0` and `1` of an edge of the icosahedron the same label and is otherwise a bijection
of the vertices with the labels of the points; a triangle of labels is a face of the minimizer if and only if it is
the image of a face of the icosahedron. -/
theorem faces_eq_contracted_icosahedron :
    (0, 1, 2) ∈ icoFaces ∧
    (∀ v w : Fin 12, icoLabel v = icoLabel w → v = w ∨ (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0)) ∧
    (∀ a : Fin 11, ∃ v : Fin 12, icoLabel v = a) ∧
    ∀ a b c : Fin 11, a < b → b < c →
      ((a, b, c) ∈ faces ↔
        ∃ f ∈ icoFaces, ({icoLabel f.1, icoLabel f.2.1, icoLabel f.2.2} : Finset (Fin 11)) = {a, b, c}) :=
  ⟨by decide, icoLabel_inj, icoLabel_surj, faces_iff_icoImage⟩

end N11.Structure
