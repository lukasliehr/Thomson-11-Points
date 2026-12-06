module

public import N11.Structure.Shape
public import N11.Analytic.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# The Thomson problem for 11 points: reflections

The analytic part gives, for a relabelling `s` of the points of the minimizer `X`, an orthogonal map `U` with
`U X_(s i) = X_i` (`N11/Structure/Symmetry.lean`). This file identifies such a map as a reflection and shows that
the planes of the two reflections of the minimizer are orthogonal. It is linear algebra in `ℝ³`.

* `mulVec_eq_reflect`: an orthogonal map that fixes two vectors `e₁`, `e₂` and reverses a vector `n`, where
  `det(e₁, e₂, n) ≠ 0`, is the reflection in the plane orthogonal to `n`. Indeed, `n` is orthogonal to `e₁` and
  `e₂`, and by Cramer's rule (`cramer`) a vector `v` is a combination of `e₁`, `e₂`, `n` in which the coefficient
  of `n` is `<n, v> / <n, n>`.
* `reflect_of_symmetry`: if the relabelling `s` is an involution that fixes the points `f`, `g`, `h` and exchanges
  the points `i` and `j`, and if `i` and `j` lie on different sides of the plane through `f`, `g`, `h`, then
  `X (s a)` is the image of `X a` under the reflection in the plane orthogonal to `X i - X j`.
* `perp_of_reflections`: the planes of the two reflections of the minimizer are orthogonal. The vector
  `d = X 1 + X 6 - X 7 - X 10` is reversed by both reflections, so it is a multiple of both normals; the normals
  are not parallel, so `d = 0`. Hence the first reflection maps the second normal `X 1 - X 10` to
  `X 7 - X 6 = X 1 - X 10`, and a reflection fixes a vector only if the vector is orthogonal to its normal.
-/

@[expose] public section

namespace N11.Structure

open Finset Matrix

/-! ## The reflection in a plane -/

theorem reflect_apply (n v : Fin 3 → ℝ) (k : Fin 3) :
    reflect n v k = v k - 2 * (∑ l, n l * v l) / (∑ l, n l * n l) * n k := rfl

theorem reflect_sub (n v w : Fin 3 → ℝ) : reflect n (v - w) = reflect n v - reflect n w := by
  funext k
  simp only [reflect_apply, Pi.sub_apply, Fin.sum_univ_three]
  ring

theorem reflect_comb (n v₁ v₂ v₃ v₄ : Fin 3 → ℝ) :
    reflect n (v₁ + v₂ - v₃ - v₄) = reflect n v₁ + reflect n v₂ - reflect n v₃ - reflect n v₄ := by
  funext k
  simp only [reflect_apply, Pi.add_apply, Pi.sub_apply, Fin.sum_univ_three]
  ring

/-- A vector that a reflection reverses is a multiple of the normal. -/
theorem eq_smul_of_reflect_eq_neg {n w : Fin 3 → ℝ} (h : reflect n w = -w) (k : Fin 3) :
    w k = (∑ l, n l * w l) / (∑ l, n l * n l) * n k := by
  have := congrFun h k
  rw [reflect_apply, Pi.neg_apply] at this
  linear_combination (1 / 2 : ℝ) * this

/-- A vector that is a multiple of two vectors that are not parallel is zero. -/
theorem eq_zero_of_parallel {nA nB d w : Fin 3 → ℝ} {α β : ℝ} (hA : ∀ k, d k = α * nA k)
    (hB : ∀ k, d k = β * nB k) (hw : det3 nA nB w ≠ 0) (k : Fin 3) : d k = 0 := by
  have e1 : α * det3 nA nB w = det3 d nB w := by
    unfold det3
    rw [hA 0, hA 1, hA 2]
    ring
  have e2 : det3 d nB w = 0 := by
    unfold det3
    rw [hB 0, hB 1, hB 2]
    ring
  have hα : α = 0 := by
    rcases mul_eq_zero.mp (e1.trans e2) with h | h
    · exact h
    · exact absurd h hw
  rw [hA k, hα, zero_mul]

/-- **Cramer's rule**: `det(f, g, n) v = det(v, g, n) f + det(f, v, n) g + det(f, g, v) n`. -/
theorem cramer (f g n v : Fin 3 → ℝ) (k : Fin 3) :
    det3 f g n * v k = det3 v g n * f k + det3 f v n * g k + det3 f g v * n k := by
  match k with
  | 0 => unfold det3; ring
  | 1 => unfold det3; ring
  | 2 => unfold det3; ring

/-- **An orthogonal map that fixes two vectors and reverses a third one is a reflection.** -/
theorem mulVec_eq_reflect {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {e₁ e₂ n : Fin 3 → ℝ} (h₁ : U.mulVec e₁ = e₁) (h₂ : U.mulVec e₂ = e₂) (hn : U.mulVec n = -n)
    (hD : det3 e₁ e₂ n ≠ 0) (v : Fin 3 → ℝ) : U.mulVec v = reflect n v := by
  -- `n` is orthogonal to `e₁` and `e₂`
  have neg_sum : ∀ w : Fin 3 → ℝ, ∑ c, (-n) c * w c = -∑ c, n c * w c := fun w => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [Pi.neg_apply]; ring
  have o₁ : ∑ c, n c * e₁ c = 0 := by
    have h := N11.Analytic.dot_mulVec U hU n e₁
    rw [hn, h₁, neg_sum] at h
    linarith
  have o₂ : ∑ c, n c * e₂ c = 0 := by
    have h := N11.Analytic.dot_mulVec U hU n e₂
    rw [hn, h₂, neg_sum] at h
    linarith
  -- the image of `v`, from Cramer's rule
  have cv : det3 e₁ e₂ n • v = det3 v e₂ n • e₁ + det3 e₁ v n • e₂ + det3 e₁ e₂ v • n := by
    funext k
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact cramer e₁ e₂ n v k
  have cu := congrArg U.mulVec cv
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, h₁, h₂, hn] at cu
  -- `<n, n>` does not vanish
  have nn : ∑ l, n l * n l ≠ 0 := by
    intro h0
    apply hD
    unfold det3
    rw [eq_zero_of_sum_sq h0 0, eq_zero_of_sum_sq h0 1, eq_zero_of_sum_sq h0 2]
    ring
  -- the coefficient of `n`
  have gam : det3 e₁ e₂ v * ∑ l, n l * n l = det3 e₁ e₂ n * ∑ l, n l * v l := by
    have c0 := cramer e₁ e₂ n v 0
    have c1 := cramer e₁ e₂ n v 1
    have c2 := cramer e₁ e₂ n v 2
    simp only [Fin.sum_univ_three] at o₁ o₂ ⊢
    linear_combination (-(det3 v e₂ n)) * o₁ - det3 e₁ v n * o₂ - n 0 * c0 - n 1 * c1 - n 2 * c2
  have hS : (∑ l, n l * v l) / (∑ l, n l * n l) = det3 e₁ e₂ v / det3 e₁ e₂ n := by
    rw [div_eq_div_iff nn hD]
    linarith
  have hq : det3 e₁ e₂ n * (det3 e₁ e₂ v / det3 e₁ e₂ n) = det3 e₁ e₂ v := by
    field_simp
  funext k
  have ck := congrFun cu k
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul] at ck
  rw [reflect_apply, mul_div_assoc, hS]
  apply mul_left_cancel₀ hD
  rw [ck]
  linear_combination (2 * n k) * hq - cramer e₁ e₂ n v k

/-! ## The reflections of a configuration -/

/-- **A symmetry of a configuration that is a reflection.** Let the relabelling `s` be an involution that fixes
the points `f`, `g`, `h` and exchanges the points `i` and `j`, which lie on different sides of the plane through
`f`, `g`, `h`. If an orthogonal map maps `X (s a)` to `X a` for all `a`, then `X (s a)` is the image of `X a` under
the reflection in the plane orthogonal to `X i - X j`. -/
theorem reflect_of_symmetry {X : Fin 11 → Fin 3 → ℝ} {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {s : Equiv.Perm (Fin 11)} (hinv : ∀ i, s (s i) = i)
    (hs : ∀ i, U.mulVec (X (s i)) = X i) {i j f g h : Fin 11} (hij : s i = j) (hf : s f = f) (hg : s g = g)
    (hh : s h = h) (hD : orient X f g h i - orient X f g h j ≠ 0) (a : Fin 11) :
    X (s a) = reflect (X i - X j) (X a) := by
  have hUa : ∀ a, U.mulVec (X a) = X (s a) := fun a => by
    have := hs (s a)
    rw [hinv] at this
    exact this
  have hji : s j = i := by rw [← hij, hinv]
  have e₁ : U.mulVec (edge X f g) = edge X f g := by
    have e : edge X f g = X g - X f := rfl
    rw [e, Matrix.mulVec_sub, hUa, hUa, hg, hf]
  have e₂ : U.mulVec (edge X f h) = edge X f h := by
    have e : edge X f h = X h - X f := rfl
    rw [e, Matrix.mulVec_sub, hUa, hUa, hh, hf]
  have en : U.mulVec (X i - X j) = -(X i - X j) := by
    rw [Matrix.mulVec_sub, hUa, hUa, hij, hji, neg_sub]
  have hD' : det3 (edge X f g) (edge X f h) (X i - X j) ≠ 0 := by
    have e : det3 (edge X f g) (edge X f h) (X i - X j) = orient X f g h i - orient X f g h j := by
      simp only [orient, det3, edge, Pi.sub_apply]
      ring
    rw [e]
    exact hD
  rw [← hUa a]
  exact mulVec_eq_reflect hU e₁ e₂ en hD' (X a)

/-- **The planes of the two reflections of the minimizer are orthogonal.** -/
theorem perp_of_reflections {X : Fin 11 → Fin 3 → ℝ}
    (hA : ∀ a, X (sigA a) = reflect (X 1 - X 7) (X a)) (hB : ∀ a, X (sigB a) = reflect (X 1 - X 10) (X a))
    (hw : orient X 1 7 10 0 ≠ 0) : ∑ k, (X 1 k - X 7 k) * (X 1 k - X 10 k) = 0 := by
  -- the values of the relabellings
  have a1 : sigA 1 = 7 := by decide
  have a6 : sigA 6 = 10 := by decide
  have a7 : sigA 7 = 1 := by decide
  have a10 : sigA 10 = 6 := by decide
  have b1 : sigB 1 = 10 := by decide
  have b6 : sigB 6 = 7 := by decide
  have b7 : sigB 7 = 6 := by decide
  have b10 : sigB 10 = 1 := by decide
  -- the two normals are not parallel
  have hw' : det3 (X 1 - X 7) (X 1 - X 10) (edge X 1 0) ≠ 0 := by
    have e : det3 (X 1 - X 7) (X 1 - X 10) (edge X 1 0) = orient X 1 7 10 0 := by
      simp only [orient, det3, edge, Pi.sub_apply]
      ring
    rw [e]
    exact hw
  -- both reflections reverse the vector `X 1 + X 6 - X 7 - X 10`
  have rA : reflect (X 1 - X 7) (X 1 + X 6 - X 7 - X 10) = -(X 1 + X 6 - X 7 - X 10) := by
    rw [reflect_comb, ← hA 1, ← hA 6, ← hA 7, ← hA 10, a1, a6, a7, a10]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  have rB : reflect (X 1 - X 10) (X 1 + X 6 - X 7 - X 10) = -(X 1 + X 6 - X 7 - X 10) := by
    rw [reflect_comb, ← hB 1, ← hB 6, ← hB 7, ← hB 10, b1, b6, b7, b10]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    ring
  -- so this vector is zero
  have d0 : ∀ k, (X 1 + X 6 - X 7 - X 10) k = 0 :=
    eq_zero_of_parallel (eq_smul_of_reflect_eq_neg rA) (eq_smul_of_reflect_eq_neg rB) hw'
  -- the first reflection fixes the second normal
  have rn : reflect (X 1 - X 7) (X 1 - X 10) = X 1 - X 10 := by
    rw [reflect_sub, ← hA 1, ← hA 10, a1, a10]
    funext k
    have := d0 k
    simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
    linarith
  have hk : ∀ k, 2 * (∑ l, (X 1 - X 7) l * (X 1 - X 10) l) / (∑ l, (X 1 - X 7) l * (X 1 - X 7) l)
      * (X 1 - X 7) k = 0 := by
    intro k
    have := congrFun rn k
    rw [reflect_apply] at this
    linarith
  have nn : ∑ l, (X 1 - X 7) l * (X 1 - X 7) l ≠ 0 := by
    intro h0
    apply hw'
    unfold det3
    rw [eq_zero_of_sum_sq h0 0, eq_zero_of_sum_sq h0 1, eq_zero_of_sum_sq h0 2]
    ring
  have hS : ∑ l, (X 1 - X 7) l * (X 1 - X 10) l = 0 := by
    by_contra hne
    have hc : 2 * (∑ l, (X 1 - X 7) l * (X 1 - X 10) l) / (∑ l, (X 1 - X 7) l * (X 1 - X 7) l) ≠ 0 :=
      div_ne_zero (mul_ne_zero two_ne_zero hne) nn
    have hz : ∀ k, (X 1 - X 7) k = 0 := fun k => by
      rcases mul_eq_zero.mp (hk k) with h | h
      · exact absurd h hc
      · exact h
    exact nn (Finset.sum_eq_zero fun l _ => by rw [hz l, zero_mul])
  simpa only [Pi.sub_apply] using hS

end N11.Structure
