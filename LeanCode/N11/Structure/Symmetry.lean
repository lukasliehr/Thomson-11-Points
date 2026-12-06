module

public import N11.Analytic.Main
public import N11.Structure.Shape

/-!
# The Thomson problem for 11 points: the symmetries of the minimizer

Let `s` be a relabelling of the points that changes the inner products of the candidate `Xdec` by at most
`2 · 10⁻¹⁵`. This file shows that the minimizer `X` of the theorem has the symmetry of this relabelling: there is an
orthogonal map `U` with `U X_(s i) = X_i` for all `i` (`thomson11_sym_of`).

The proof repeats the argument of uniqueness of the analytic part (`N11/Analytic`) for the relabelled minimizer,
and its theorems are in the namespace `N11.Analytic`.

* `aligned_of_confine`: the aligned form of a minimizer for a *given* relabelling `σ` with
  `∑_(a<b) (<x_σa, x_σb> - τ_ab)² < 1/9000`. This is the proof of `aligned_near` (`N11/Analytic/Main.lean`), in
  which the relabelling comes from the theorem of the route; the proof uses the relabelling through this inequality
  only.
* `gram_close`: the inner products of a configuration within `10⁻¹⁰` of the candidate differ from those of the
  candidate by at most `10⁻⁹`.
* `confine_perm`: for a configuration `Z` within `10⁻¹⁰` of the candidate the relabelled configuration `Z ∘ s`
  satisfies the inequality. Indeed, `<Z_sa, Z_sb> - τ_ab` is the sum of `<p_a, p_b> - τ_ab`, whose squares add up
  to at most `2⁻⁴⁵` (the link), and of an error of at most `3 · 10⁻⁹`.
* `symmetry_of`: the minimizer `Z` of the theorem is critical and lies near the reference configuration `p` in the
  gauge. The relabelled configuration `Z ∘ s` is a minimizer too, and its aligned form `U (Z ∘ s)` lies near `p`
  in the gauge. By `unique` it equals `Z`.
* `thomson11_sym_of`: the theorem for 11 points (the proof of `thomson11_of`) together with this symmetry for
  every such relabelling.
-/

@[expose] public section

namespace N11.Analytic

open Finset Matrix N11.Local

section Symmetry

variable {p a b c : ℕ → ℕ → ℝ} {K : Consts}

/-- **The aligned form of a minimizer for a given relabelling.** -/
theorem aligned_of_confine (G : G7 p a b c K) (hK : CK K) {τ : ℕ → ℕ → ℝ}
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 45)
    {x : Fin 11 → Fin 3 → ℝ} (hx : OnSphere x) (hinj : Function.Injective x)
    (hmin : ∀ x' : Fin 11 → Fin 3 → ℝ, OnSphere x' → Function.Injective x' → energy x ≤ energy x')
    (σ : Equiv.Perm (Fin 11))
    (hc : sumP (fun a b => (dot (toN (fun c => x (σ c)) a) (toN (fun c => x (σ c)) b) - τ a b) ^ 2) < 1 / 9000) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, NearP p (toN (alignC U σ x)) := by
  -- the alignment of the scaled configuration
  set Y : Fin 11 → Fin 3 → ℝ := fun a => nrm p a • x (σ a) with hY
  set P : Fin 11 → Fin 3 → ℝ := fun a k => p a k with hP
  obtain ⟨U, hU, hsym, hpsd⟩ := exists_align Y P
  refine ⟨U, hU, ?_⟩
  set z := alignC U σ x with hz_def
  set zN := toN z with hzN
  have hzs : OnSphere z := onSphere_alignC hU σ hx
  have hzi : Function.Injective z := injective_alignC hU σ hinj
  have hsph : ∀ i, i < 11 → dot (zN i) (zN i) = 1 := (onSphere_iff_dot z).mp hzs
  have hdist := dot_lt_of_inj hzs hzi
  -- the inner products are those of the relabelled configuration
  have hdot : ∀ i j, i < 11 → j < 11 → dot (zN i) (zN j) = dot (toN (fun c => x (σ c)) i) (toN (fun c => x (σ c)) j) := by
    intro i j hi hj
    have e1 := dot_toN z ⟨i, hi⟩ ⟨j, hj⟩
    have e2 := dot_toN (fun c => x (σ c)) ⟨i, hi⟩ ⟨j, hj⟩
    simp only at e1 e2
    rw [e1, e2]
    exact dot_mulVec U hU _ _
  have hc' : sumP (fun a b => (dot (zN a) (zN b) - τ a b) ^ 2) < 1 / 9000 := by
    have e : sumP (fun a b => (dot (zN a) (zN b) - τ a b) ^ 2)
        = sumP (fun a b => (dot (toN (fun c => x (σ c)) a) (toN (fun c => x (σ c)) b) - τ a b) ^ 2) :=
      sumP_congr fun i j hij hj => by rw [hdot i j (by omega) hj]
    rw [e]
    exact hc
  -- the matrix of the alignment in the form of `N11/Local`
  have hS : ∀ k l : Fin 3, alignS Y P U k l = ∑ i ∈ range 11, scl p zN i k * p i l := by
    intro k l
    unfold alignS
    rw [← sum_fin11 (fun i => scl p zN i k * p i l)]
    refine sum_congr rfl fun i _ => ?_
    have e1 : U.mulVec (Y i) k = nrm p i * z i k := by
      rw [hY]
      simp only
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [e1, hP]
    unfold scl
    rw [hzN, toN_apply]
  have hA : Aligned p (scl p zN) := by
    refine ⟨fun i hi => ?_, fun k l hk hl => ?_, fun u => ?_⟩
    · unfold scl
      rw [dot_smul_smul, hsph i hi, mul_one, ← sq, nrm_sq G hK hi]
    · have := hsym ⟨k, hk⟩ ⟨l, hl⟩
      rw [hS, hS] at this
      exact this
    · have h1 := hpsd (fun k => u k)
      have e : ∑ k : Fin 3, ∑ l : Fin 3, u k * u l * alignS Y P U k l
          = ∑ k ∈ range 3, ∑ l ∈ range 3, u k * u l * ∑ i ∈ range 11, scl p zN i k * p i l := by
        rw [← sum_fin3 (fun k => ∑ l ∈ range 3, u k * u l * ∑ i ∈ range 11, scl p zN i k * p i l)]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_fin3 (fun l => u k * u l * ∑ i ∈ range 11, scl p zN i k * p i l)]
        exact sum_congr rfl fun l _ => by rw [hS]
      rw [e] at h1
      exact h1
  have hΔ := confine_y G hK hlink hsph hc'
  have hX := X_small G hK hA hΔ
  -- the minimality against the normalized reference configuration
  have hph := ofN_valid (fun i hi => phat_sph G hK hi) (fun i j hi hj hij => phat_lt G hK hi hj hij)
  have hEz : En zN ≤ En (phat p) := by
    have h1 := hmin (ofN (phat p)) hph.1 hph.2
    rw [← energy_alignC hU σ x, energy_eq_En z hzs, energy_ofN _ hph.1] at h1
    exact h1
  have hclose := close_of_min G hK hsph hdist hA hX hEz
  exact ⟨hsph, hclose, hA.sym⟩

/-- **The inner products of a configuration near the candidate.** -/
theorem gram_close {y : Fin 11 → Fin 3 → ℝ} (hy : ∀ i k, |y i k - Xdec i k| ≤ 1 / 10 ^ 10) (i j : Fin 11) :
    |∑ k, y i k * y j k - ∑ k, Xdec i k * Xdec j k| ≤ 1 / 10 ^ 9 := by
  have term : ∀ k, |y i k * y j k - Xdec i k * Xdec j k| ≤ 3 / 10 ^ 10 := by
    intro k
    have h1 := hy i k
    have h2 := hy j k
    have h3 := N11.Structure.abs_Xdec_le i k
    have h4 := N11.Structure.abs_Xdec_le j k
    have h5 : |y j k| ≤ 2 := by
      have a1 := abs_le.mp h2
      have a2 := abs_le.mp h4
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have e : y i k * y j k - Xdec i k * Xdec j k
        = (y i k - Xdec i k) * y j k + Xdec i k * (y j k - Xdec j k) := by ring
    have t1 : |(y i k - Xdec i k) * y j k| ≤ 1 / 10 ^ 10 * 2 := by
      rw [abs_mul]
      exact mul_le_mul h1 h5 (abs_nonneg _) (by norm_num)
    have t2 : |Xdec i k * (y j k - Xdec j k)| ≤ 1 * (1 / 10 ^ 10) := by
      rw [abs_mul]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    norm_num at t1 t2 ⊢
    linarith
  have e : ∑ k, y i k * y j k - ∑ k, Xdec i k * Xdec j k
      = (y i 0 * y j 0 - Xdec i 0 * Xdec j 0) + (y i 1 * y j 1 - Xdec i 1 * Xdec j 1)
        + (y i 2 * y j 2 - Xdec i 2 * Xdec j 2) := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    ring
  rw [e]
  refine le_trans (abs_add_three _ _ _) ?_
  have t0 := term 0
  have t1 := term 1
  have t2 := term 2
  norm_num at t0 t1 t2 ⊢
  linarith

/-- **The confinement of a relabelled configuration.** -/
theorem confine_perm {τ : ℕ → ℕ → ℝ}
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 45)
    (hdec : ∀ (i : Fin 11) (k : Fin 3), |p i k - Xdec i k| ≤ 5 / 10 ^ 16)
    {Z : Fin 11 → Fin 3 → ℝ} (hZ : ∀ i k, |Z i k - Xdec i k| ≤ 1 / 10 ^ 10) (s : Equiv.Perm (Fin 11))
    (hs : ∀ i j : Fin 11, |∑ k, Xdec (s i) k * Xdec (s j) k - ∑ k, Xdec i k * Xdec j k| ≤ 2 / 10 ^ 15) :
    sumP (fun a b => (dot (toN (fun c => Z (s c)) a) (toN (fun c => Z (s c)) b) - τ a b) ^ 2) < 1 / 9000 := by
  have hp : ∀ i j : Fin 11, |∑ k : Fin 3, p i k * p j k - ∑ k, Xdec i k * Xdec j k| ≤ 1 / 10 ^ 9 :=
    gram_close (y := fun i k => p i k) (fun i k => le_trans (hdec i k) (by norm_num))
  have hpt : ∀ a b, a < b → b < 11 →
      (dot (toN (fun c => Z (s c)) a) (toN (fun c => Z (s c)) b) - τ a b) ^ 2
        ≤ 18 / 10 ^ 18 + 2 * (dot (p a) (p b) - τ a b) ^ 2 := by
    intro a b hab hb
    have ha : a < 11 := by omega
    have e1 : dot (toN (fun c => Z (s c)) a) (toN (fun c => Z (s c)) b)
        = ∑ k : Fin 3, Z (s ⟨a, ha⟩) k * Z (s ⟨b, hb⟩) k := dot_toN (fun c => Z (s c)) ⟨a, ha⟩ ⟨b, hb⟩
    have e2 : dot (p a) (p b) = ∑ k : Fin 3, p a k * p b k := by
      unfold dot
      exact (sum_fin3 (fun c => p a c * p b c)).symm
    have h1 := abs_le.mp (gram_close hZ (s ⟨a, ha⟩) (s ⟨b, hb⟩))
    have h2 := abs_le.mp (hs ⟨a, ha⟩ ⟨b, hb⟩)
    have h3 : |∑ k : Fin 3, p a k * p b k - ∑ k, Xdec ⟨a, ha⟩ k * Xdec ⟨b, hb⟩ k| ≤ 1 / 10 ^ 9 :=
      hp ⟨a, ha⟩ ⟨b, hb⟩
    have h3' := abs_le.mp h3
    have hE : |dot (toN (fun c => Z (s c)) a) (toN (fun c => Z (s c)) b) - dot (p a) (p b)| ≤ 3 / 10 ^ 9 := by
      rw [e1, e2, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
    have hE' := abs_le.mp hE
    have hE2 : (dot (toN (fun c => Z (s c)) a) (toN (fun c => Z (s c)) b) - dot (p a) (p b)) ^ 2
        ≤ 9 / 10 ^ 18 := by
      nlinarith [hE'.1, hE'.2]
    nlinarith [sq_nonneg ((dot (toN (fun c => Z (s c)) a) (toN (fun c => Z (s c)) b) - dot (p a) (p b))
      - (dot (p a) (p b) - τ a b))]
  have hsum := sumP_le hpt
  rw [sumP_add, sumP_const, sumP_mul] at hsum
  have hn : (55 : ℝ) * (18 / 10 ^ 18) + 2 * (1 / 2 ^ 45) < 1 / 9000 := by norm_num
  linarith

/-- **A symmetry of the minimizer.** Let `Z` be a minimizer that is critical and lies near the reference
configuration `p` in the gauge, and let `s` be a relabelling that changes the inner products of the candidate by at
most `2 · 10⁻¹⁵`. Then an orthogonal map `U` maps the point `Z (s i)` to the point `Z i` for all `i`. -/
theorem symmetry_of (G : G7 p a b c K) (hK : CK K) {τ : ℕ → ℕ → ℝ}
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 45)
    (hdec : ∀ (i : Fin 11) (k : Fin 3), |p i k - Xdec i k| ≤ 5 / 10 ^ 16)
    {Z : Fin 11 → Fin 3 → ℝ} (hZs : OnSphere Z) (hZi : Function.Injective Z) (hN : NearP p (toN Z))
    (hcrit : ∀ i, i < 11 → ∀ k, k < 3 →
      frc (toN Z) (alpha (toN Z)) i k = dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * toN Z i k)
    (hmin : ∀ x' : Fin 11 → Fin 3 → ℝ, OnSphere x' → Function.Injective x' → energy Z ≤ energy x')
    (hZd : ∀ i k, |Z i k - Xdec i k| ≤ 1 / 10 ^ 10) (s : Equiv.Perm (Fin 11))
    (hs : ∀ i j : Fin 11, |∑ k, Xdec (s i) k * Xdec (s j) k - ∑ k, Xdec i k * Xdec j k| ≤ 2 / 10 ^ 15) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, U.mulVec (Z (s i)) = Z i := by
  have hc := confine_perm hlink hdec hZd s hs
  obtain ⟨U, hU, hN'⟩ := aligned_of_confine G hK hlink hZs hZi hmin s hc
  have hEn : En (toN (alignC U s Z)) ≤ En (toN Z) := by
    rw [← energy_eq_En _ (onSphere_alignC hU s hZs), ← energy_eq_En Z hZs, energy_alignC hU s Z]
  have hu := unique G hK hN hN' hcrit hEn
  refine ⟨U, hU, fun i => ?_⟩
  funext k
  have := hu i i.isLt k k.isLt
  rw [toN_apply, toN_apply] at this
  exact this

/-- **The theorem for 11 points with the symmetries of the minimizer.** The configuration `X` has the properties
of `Thomson11`, and for every relabelling `s` that changes the inner products of the candidate by at most
`2 · 10⁻¹⁵` an orthogonal map maps the point `X (s i)` to the point `X i` for all `i`. -/
theorem thomson11_sym_of (G : G7 p a b c K) (hK : CK K) {τ : ℕ → ℕ → ℝ} (hR : RouteHyp τ)
    (hlink : sumP (fun a b => (dot (p a) (p b) - τ a b) ^ 2) ≤ 1 / 2 ^ 45)
    (hne : ∃ x : Fin 11 → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) ∧ Function.Injective x ∧
      N11.Circ.energy x ≤ Etop)
    (hdec : ∀ (i : Fin 11) (k : Fin 3), |p i k - Xdec i k| ≤ 5 / 10 ^ 16) :
    ∃ X : Fin 11 → Fin 3 → ℝ,
      (OnSphere X ∧ Function.Injective X ∧ (∀ i k, |X i k - Xdec i k| ≤ 1 / 10 ^ 10) ∧
        (4059644951 : ℝ) / 10 ^ 8 < energy X ∧ energy X ≤ 4059645051 / 10 ^ 8 ∧
          ∀ x : Fin 11 → Fin 3 → ℝ, OnSphere x → Function.Injective x →
            energy X ≤ energy x ∧ (energy x = energy X → Congruent X x)) ∧
        ∀ s : Equiv.Perm (Fin 11),
          (∀ i j : Fin 11, |∑ k, Xdec (s i) k * Xdec (s j) k - ∑ k, Xdec i k * Xdec j k| ≤ 2 / 10 ^ 15) →
            ∃ U ∈ Matrix.orthogonalGroup (Fin 3) ℝ, ∀ i, U.mulVec (X (s i)) = X i := by
  -- a minimizer
  obtain ⟨x0, hx0u, hx0i, hx0E⟩ := hne
  have hx0s : OnSphere (ofE x0) := onSphere_of_norm _ (by rw [toE_ofE]; exact hx0u)
  have hx0j : Function.Injective (ofE x0) := by
    intro i j hij
    apply hx0i
    rw [← toE_ofE x0]
    unfold toE
    rw [hij]
  have hx0E' : energy (ofE x0) ≤ Etop := by rw [← circ_energy_toE, toE_ofE]; exact hx0E
  obtain ⟨X1, hX1s, hX1i, hX1E, hX1min⟩ := exists_minimizer (by norm_num) hx0s hx0j hx0E'
  -- its aligned form
  obtain ⟨U, hU, σ, hN, hlow⟩ := aligned_near G hK hR hlink hX1s hX1i hX1E hX1min
  set Z := alignC U σ X1 with hZ
  have hZs : OnSphere Z := onSphere_alignC hU σ hX1s
  have hZi : Function.Injective Z := injective_alignC hU σ hX1i
  have hZE : energy Z = energy X1 := energy_alignC hU σ X1
  -- `Z` is critical
  have hcrit : ∀ i, i < 11 → ∀ k, k < 3 →
      frc (toN Z) (alpha (toN Z)) i k = dot (frc (toN Z) (alpha (toN Z)) i) (toN Z i) * toN Z i k := by
    have hsph := (onSphere_iff_dot Z).mp hZs
    have hsep : ∀ i j, i < 11 → j < 11 → i ≠ j → 1 / Etop ^ 2 ≤ 2 - 2 * dot (toN Z i) (toN Z j) := by
      intro i j hi hj hij
      have h1 := sep_of_energy_le (B := Etop) (by norm_num) Z hZi (hZE.le.trans hX1E) ⟨i, hi⟩ ⟨j, hj⟩
        (fun h => hij (Fin.mk.inj h))
      rw [sqdist_eq, hZs ⟨i, hi⟩, hZs ⟨j, hj⟩] at h1
      have e : dot (toN Z i) (toN Z j) = ∑ k, Z ⟨i, hi⟩ k * Z ⟨j, hj⟩ k := dot_toN Z ⟨i, hi⟩ ⟨j, hj⟩
      linarith
    have hmin : IsMinN (toN Z) := by
      intro z' hz' hd'
      obtain ⟨h1, h2⟩ := ofN_valid hz' hd'
      have h3 := hX1min (ofN z') h1 h2
      rw [← hZE, energy_eq_En Z hZs, energy_ofN z' h1] at h3
      exact h3
    exact critical hsph (by norm_num) hsep hmin
  -- the coordinates
  have hZd : ∀ i k, |Z i k - Xdec i k| ≤ 1 / 10 ^ 10 := by
    intro i k
    have h1 := hN.close i i.isLt
    have h2 := sq_le_dot_self (fun k => toN Z i k - p i k) k.isLt
    rw [toN_apply] at h2
    have h3 : |Z i k - p i k| ≤ 1 / 10 ^ 11 := abs_le_of_sq_le_sq (by norm_num at h1 ⊢; linarith) (by norm_num)
    have h4 := hdec i k
    have h5 := abs_sub_le (Z i k) (p i k) (Xdec i k)
    have h6 : (1 : ℝ) / 10 ^ 11 + 5 / 10 ^ 16 ≤ 1 / 10 ^ 10 := by norm_num
    linarith
  refine ⟨Z, ⟨hZs, hZi, hZd, ?_, ?_, ?_⟩, ?_⟩
  · rw [hZE]
    have e : (4059644951 : ℝ) / 10 ^ 8 = 4059644951 / 100000000 := by norm_num
    rw [e]
    exact hlow
  · rw [hZE]
    have e : (4059645051 : ℝ) / 10 ^ 8 = Etop := by norm_num
    rw [e]
    exact hX1E
  · intro x hx hinj
    have hZx : energy Z ≤ energy x := by rw [hZE]; exact hX1min x hx hinj
    refine ⟨hZx, fun heq => ?_⟩
    -- `x` is a minimizer; its aligned form is `Z`
    have hxE : energy x ≤ Etop := by rw [heq, hZE]; exact hX1E
    have hxmin : ∀ x' : Fin 11 → Fin 3 → ℝ, OnSphere x' → Function.Injective x' → energy x ≤ energy x' := by
      intro x' h1 h2
      rw [heq, hZE]
      exact hX1min x' h1 h2
    obtain ⟨U', hU', σ', hN', _⟩ := aligned_near G hK hR hlink hx hinj hxE hxmin
    have hEn : En (toN (alignC U' σ' x)) ≤ En (toN Z) := by
      rw [← energy_eq_En _ (onSphere_alignC hU' σ' hx), ← energy_eq_En Z hZs, energy_alignC hU' σ' x, heq]
    have hu := unique G hK hN hN' hcrit hEn
    have hZ' : alignC U' σ' x = Z := by
      funext i k
      have := hu i i.isLt k k.isLt
      rw [toN_apply, toN_apply] at this
      exact this
    -- the inverse of the orthogonal map
    have hUt : U'ᵀ * U' = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hU'
    have hUt' : U'ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact hUt
    refine ⟨U'ᵀ, hUt', σ'.symm, fun i => ?_⟩
    have h1 : U'.mulVec (x (σ' (σ'.symm i))) = Z (σ'.symm i) := by
      rw [← hZ']
      rfl
    rw [Equiv.apply_symm_apply] at h1
    rw [← h1, Matrix.mulVec_mulVec, hUt, Matrix.one_mulVec]
  · -- the symmetries
    intro s hs
    exact symmetry_of G hK hlink hdec hZs hZi hN hcrit
      (fun x' h1 h2 => by rw [hZE]; exact hX1min x' h1 h2) hZd s hs

end Symmetry

end N11.Analytic
