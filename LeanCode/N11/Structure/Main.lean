module

public import N11.Structure.Symmetry
public import N11.Structure.Group

/-!
# The Thomson problem for 11 points: the shape and the symmetry of the minimizer

`N11.thomson11_structure_of`: the proposition `Thomson11Structure` (`N11/Structure/Statement.lean`) follows from
the computational statements from which `N11.thomson11_of` derives the theorem for 11 points. No further
certificate is needed.

The proof. `N11.Analytic.thomson11_sym_of` gives the minimizer `X` of the theorem and, for every relabelling that
changes the inner products of the candidate `Xdec` by at most `2 · 10⁻¹⁵`, an orthogonal map that maps `X` to
itself with this relabelling. The two relabellings `sigA` and `sigB` change the inner products of the candidate by
at most `1.5 · 10⁻¹⁵`, which the kernel checks with integers (`sigA_gramZ`, `sigB_gramZ`). The two orthogonal maps
are reflections (`reflect_of_symmetry`), and their planes are orthogonal (`perp_of_reflections`). The faces of `X`
are those of every configuration within `10⁻¹⁰` of the candidate (`isFace_iff`), and a symmetry of `X` permutes
these faces, which leaves the four maps of the group `C2v` (`symmetry_group`).
-/

@[expose] public section

namespace N11.Structure

open Finset Matrix

/-! ## The inner products of the candidate under the two relabellings -/

/-- The inner product of two points of the candidate in units of `10⁻³⁰`. -/
def gramZ (i j : Fin 11) : ℤ := XdecZ i 0 * XdecZ j 0 + XdecZ i 1 * XdecZ j 1 + XdecZ i 2 * XdecZ j 2

theorem gram_Xdec (i j : Fin 11) : ∑ k, Xdec i k * Xdec j k = (gramZ i j : ℝ) / 10 ^ 30 := by
  simp only [Fin.sum_univ_three, Xdec, gramZ]
  push_cast
  ring

/-- The relabelling `sigA` changes the inner products of the candidate by at most `2 · 10⁻¹⁵`. -/
theorem sigA_gramZ : ∀ i j : Fin 11, |gramZ (sigA i) (sigA j) - gramZ i j| ≤ 2 * 10 ^ 15 := by decide +kernel

/-- The relabelling `sigB` changes the inner products of the candidate by at most `2 · 10⁻¹⁵`. -/
theorem sigB_gramZ : ∀ i j : Fin 11, |gramZ (sigB i) (sigB j) - gramZ i j| ≤ 2 * 10 ^ 15 := by decide +kernel

theorem gram_perm {s : Equiv.Perm (Fin 11)}
    (h : ∀ i j : Fin 11, |gramZ (s i) (s j) - gramZ i j| ≤ 2 * 10 ^ 15) (i j : Fin 11) :
    |∑ k, Xdec (s i) k * Xdec (s j) k - ∑ k, Xdec i k * Xdec j k| ≤ 2 / 10 ^ 15 := by
  have h' : ((|gramZ (s i) (s j) - gramZ i j| : ℤ) : ℝ) ≤ ((2 * 10 ^ 15 : ℤ) : ℝ) := Int.cast_le.mpr (h i j)
  push_cast at h'
  rw [gram_Xdec, gram_Xdec, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 30),
    div_le_iff₀ (by positivity)]
  exact le_of_le_of_eq h' (by norm_num)

theorem sigA_inv : ∀ i : Fin 11, sigA (sigA i) = i := by decide +kernel

theorem sigB_inv : ∀ i : Fin 11, sigB (sigB i) = i := by decide +kernel

end N11.Structure

namespace N11

open N11.Structure N11.Local

/-- **The shape and the symmetry of the minimizer for 11 points from the computational statements**: the
hypotheses are those of `N11.thomson11_of`. -/
theorem thomson11_structure_of {p a b c : ℕ → ℕ → ℝ} {K : Consts} (G : G7 p a b c K) (hK : N11.Analytic.CK K)
    {τ : ℕ → ℕ → ℝ} (hR : N11.Analytic.RouteHyp τ)
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 45)
    (hne : ∃ x : Fin 11 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧
      N11.Circ.energy x ≤ 4059645051 / 100000000)
    (hdec : ∀ (i : Fin 11) (k : Fin 3), |p i k - Xdec i k| ≤ 5 / 10 ^ 16) :
    Thomson11Structure := by
  obtain ⟨X, hT, hsym⟩ := N11.Analytic.thomson11_sym_of G hK hR hlink hne hdec
  have hnear : Near X := hT.2.2.1
  obtain ⟨UA, hUA, hA⟩ := hsym sigA (gram_perm sigA_gramZ)
  obtain ⟨UB, hUB, hB⟩ := hsym sigB (gram_perm sigB_gramZ)
  -- the sides of the points that the reflections exchange
  have o1 : 0 < orient X 0 4 5 1 := orient_pos hnear (by decide +kernel)
  have o2 : orient X 0 4 5 7 < 0 := orient_neg hnear (by decide +kernel)
  have o3 : orient X 0 2 3 1 < 0 := orient_neg hnear (by decide +kernel)
  have o4 : 0 < orient X 0 2 3 10 := orient_pos hnear (by decide +kernel)
  have o5 : 0 < orient X 1 7 10 0 := orient_pos hnear (by decide +kernel)
  -- the two reflections
  have rA : ∀ i, X (sigA i) = reflect (X 1 - X 7) (X i) :=
    reflect_of_symmetry hUA sigA_inv hA (i := 1) (j := 7) (f := 0) (g := 4) (h := 5)
      (by decide) (by decide) (by decide) (by decide)
      (ne_of_gt (show orient X 0 4 5 1 - orient X 0 4 5 7 > 0 by linarith))
  have rB : ∀ i, X (sigB i) = reflect (X 1 - X 10) (X i) :=
    reflect_of_symmetry hUB sigB_inv hB (i := 1) (j := 10) (f := 0) (g := 2) (h := 3)
      (by decide) (by decide) (by decide) (by decide)
      (ne_of_lt (show orient X 0 2 3 1 - orient X 0 2 3 10 < 0 by linarith))
  exact ⟨X, hT, fun a b c hab hbc => isFace_iff hnear hab hbc, rA, rB,
    perp_of_reflections rA rB (ne_of_gt o5), fun U hU h =>
      symmetry_group hnear hT.2.1 rA rB (fun u v => Matrix.mulVec_add U u v)
        (fun c v => Matrix.mulVec_smul U c v) (N11.Analytic.dot_mulVec U hU) h⟩

end N11
