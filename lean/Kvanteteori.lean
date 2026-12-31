
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

open Complex Matrix
open scoped ComplexConjugate

/-! ### 1. Bloch-vektoren til en ren tilstand -/

noncomputable def rx (α β : ℂ) : ℝ := 2 * (conj α * β).re
noncomputable def ry (α β : ℂ) : ℝ := 2 * (conj α * β).im
noncomputable def rz (α β : ℂ) : ℝ := Complex.normSq α - Complex.normSq β

/-- Bloch-vektoren til en normert ren tilstand har lengde 1. -/
theorem bloch_unit (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) :
    rx α β ^ 2 + ry α β ^ 2 + rz α β ^ 2 = 1 := by
  simp only [rx, ry, rz, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im] at *
  ring_nf at *
  linear_combination (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2 + 1) * h

/-- Stereografisk projeksjon fra sørpolen: (r_x + i r_y)/(1 + r_z) = β/α. -/
theorem stereographic (α β : ℂ) (h : Complex.normSq α + Complex.normSq β = 1) (hα : α ≠ 0) :
    ((rx α β : ℂ) + Complex.I * (ry α β : ℂ)) / (1 + (rz α β : ℂ)) = β / α := by
  have hnum : ((rx α β : ℂ) + Complex.I * (ry α β : ℂ)) = 2 * (conj α * β) := by
    apply Complex.ext <;> simp [rx, ry] <;> ring
  have hre : (1 + rz α β) = 2 * Complex.normSq α := by simp only [rz]; linarith
  have hden : (1 + (rz α β : ℂ)) = 2 * (conj α * α) := by
    have e : (1 + (rz α β : ℂ)) = ((1 + rz α β : ℝ) : ℂ) := by push_cast; ring
    rw [e, hre]
    push_cast
    rw [← Complex.mul_conj α]
    ring
  have hc : conj α ≠ 0 := by simpa using hα
  rw [hnum, hden]
  field_simp

/-! ### 2. Pauli-matrisene -/

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def PmI : M2 := !![1, 0; 0, 1]
def PmX : M2 := !![0, 1; 1, 0]
def PmY : M2 := !![0, -Complex.I; Complex.I, 0]
def PmZ : M2 := !![1, 0; 0, -1]

theorem pauli_sq : PmX * PmX = PmI ∧ PmY * PmY = PmI ∧ PmZ * PmZ = PmI := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [PmI, PmX, PmY, PmZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

theorem pauli_XY : PmX * PmY = Complex.I • PmZ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PmX, PmY, PmZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

theorem pauli_YZ : PmY * PmZ = Complex.I • PmX := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PmX, PmY, PmZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

theorem pauli_ZX : PmZ * PmX = Complex.I • PmY := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PmX, PmY, PmZ, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]

/-! ### 3. Tetthetsmatrise, renhet og depolariserende kanal -/

/-- ρ = (1/2)(I + r·σ) -/
noncomputable def rho (x y z : ℝ) : M2 :=
  (1 / 2 : ℂ) • (PmI + (x : ℂ) • PmX + (y : ℂ) • PmY + (z : ℂ) • PmZ)

theorem rho_trace (x y z : ℝ) : (rho x y z).trace = 1 := by
  simp [rho, PmI, PmX, PmY, PmZ, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Renheten γ = Tr(ρ²) = (1/2)(1 + |r|²). -/
theorem purity (x y z : ℝ) :
    (rho x y z * rho x y z).trace = (1 / 2 : ℂ) * (1 + ((x ^ 2 + y ^ 2 + z ^ 2 : ℝ) : ℂ)) := by
  simp [rho, PmI, PmX, PmY, PmZ, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Den depolariserende kanalen: (1−p)ρ + (p/3)(XρX + YρY + ZρZ). -/
noncomputable def depol (p : ℝ) (ρ : M2) : M2 :=
  ((1 - p : ℝ) : ℂ) • ρ + ((p / 3 : ℝ) : ℂ) • (PmX * ρ * PmX + PmY * ρ * PmY + PmZ * ρ * PmZ)

/-- For en tetthetsmatrise med spor 1 er XρX + YρY + ZρZ = 2I − ρ. -/
theorem pauli_conj_sum (ρ : M2) (h : ρ.trace = 1) :
    PmX * ρ * PmX + PmY * ρ * PmY + PmZ * ρ * PmZ = (2 : ℂ) • PmI - ρ := by
  have h00 : ρ 0 0 + ρ 1 1 = 1 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PmI, PmX, PmY, PmZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    ring_nf <;> (try simp [Complex.I_sq]) <;> (try ring_nf) <;>
    (try linear_combination h00) <;> (try linear_combination -h00) <;> (try linear_combination 2 * h00)

/-- Ekvivalent form: ℰ_p(ρ) = (1 − 4p/3)ρ + (4p/3)(I/2). -/
theorem depol_equiv (p : ℝ) (ρ : M2) (h : ρ.trace = 1) :
    depol p ρ = ((1 - 4 * p / 3 : ℝ) : ℂ) • ρ + ((4 * p / 3 : ℝ) : ℂ) • ((1 / 2 : ℂ) • PmI) := by
  unfold depol
  rw [pauli_conj_sum ρ h]
  ext i j
  simp [Matrix.smul_apply, Matrix.sub_apply]
  push_cast
  ring

/-- Kanalen krymper Bloch-vektoren: r ↦ (1 − 4p/3) r. -/
theorem depol_bloch (p x y z : ℝ) :
    depol p (rho x y z) = rho ((1 - 4 * p / 3) * x) ((1 - 4 * p / 3) * y) ((1 - 4 * p / 3) * z) := by
  rw [depol_equiv p _ (rho_trace x y z)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho, PmI, PmX, PmY, PmZ] <;> push_cast <;> ring

/-! ### 4. Magic states H og F -/

noncomputable def s2 : ℝ := Real.sqrt 2
noncomputable def s3 : ℝ := Real.sqrt 3

/-- Hadamard-porten H = (X + Z)/√2. -/
noncomputable def Had : M2 := ((1 / s2 : ℝ) : ℂ) • (PmX + PmZ)

/-- H-tilstanden |H⟩ = (cos(π/8), sin(π/8)). -/
noncomputable def ketH : Fin 2 → ℂ :=
  ![((Real.cos (Real.pi / 8) : ℝ) : ℂ), ((Real.sin (Real.pi / 8) : ℝ) : ℂ)]

theorem sqrt2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sqrt3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrt2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
theorem sqrt3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

theorem cos_pi_div_eight : Real.cos (Real.pi / 8) ^ 2 = (2 + s2) / 4 := by
  have h := Real.cos_two_mul (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.cos_pi_div_four] at h
  simp only [s2]
  linarith [h]

theorem sin_pi_div_eight : Real.sin (Real.pi / 8) ^ 2 = (2 - s2) / 4 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have hc := cos_pi_div_eight
  linarith

theorem cos_sin_pi_div_eight : Real.cos (Real.pi / 8) * Real.sin (Real.pi / 8) = s2 / 4 := by
  have h := Real.sin_two_mul (Real.pi / 8)
  have h2 : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
  rw [h2, Real.sin_pi_div_four] at h
  simp only [s2]
  linarith [h]

/-- |H⟩ er normert. -/
theorem ketH_norm : Complex.normSq (ketH 0) + Complex.normSq (ketH 1) = 1 := by
  simp only [ketH, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 8)]

theorem cos_add_sin_pi_div_eight :
    Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8) = s2 * Real.cos (Real.pi / 8) := by
  have hc := cos_pi_div_eight
  have hcs := cos_sin_pi_div_eight
  have hsq := sqrt2_sq
  have hpos1 : 0 ≤ Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8) := by
    have h1 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hpos2 : 0 ≤ s2 * Real.cos (Real.pi / 8) := by
    have h1 : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact mul_nonneg (le_of_lt sqrt2_pos) (le_of_lt h1)
  have hpy := Real.sin_sq_add_cos_sq (Real.pi / 8)
  have key : (Real.cos (Real.pi / 8) + Real.sin (Real.pi / 8)) ^ 2 = (s2 * Real.cos (Real.pi / 8)) ^ 2 := by
    nlinarith [hc, hcs, hsq, hpy]
  exact (sq_eq_sq₀ hpos1 hpos2).mp key

theorem cos_sub_sin_pi_div_eight :
    Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8) = s2 * Real.sin (Real.pi / 8) := by
  have h := cos_add_sin_pi_div_eight
  have hcs := cos_sin_pi_div_eight
  have hs := sin_pi_div_eight
  have hsq := sqrt2_sq
  have hspos : 0 < Real.sin (Real.pi / 8) := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  -- multiply by sin: (c - s) s = s2 s^2
  have key : (Real.cos (Real.pi / 8) - Real.sin (Real.pi / 8)) * Real.sin (Real.pi / 8)
      = (s2 * Real.sin (Real.pi / 8)) * Real.sin (Real.pi / 8) := by
    nlinarith [h, hcs, hs, hsq]
  exact mul_right_cancel₀ (ne_of_gt hspos) key

/-- |H⟩ er +1-egentilstand til Hadamard. -/
theorem ketH_eigen : Had.mulVec ketH = ketH := by
  have hs : (s2 : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt sqrt2_pos
  have h0 : ((Real.cos (Real.pi / 8) : ℝ) : ℂ) + ((Real.sin (Real.pi / 8) : ℝ) : ℂ)
      = (s2 : ℂ) * ((Real.cos (Real.pi / 8) : ℝ) : ℂ) := by exact_mod_cast cos_add_sin_pi_div_eight
  have h1 : ((Real.cos (Real.pi / 8) : ℝ) : ℂ) - ((Real.sin (Real.pi / 8) : ℝ) : ℂ)
      = (s2 : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ) := by exact_mod_cast cos_sub_sin_pi_div_eight
  have hinv : ((1 / s2 : ℝ) : ℂ) * (s2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (ne_of_gt sqrt2_pos), Complex.ofReal_one]
  funext i
  fin_cases i <;> simp only [Had, ketH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, PmX, PmZ]
  dsimp
  · linear_combination ((1 / s2 : ℝ) : ℂ) * h0 + ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * hinv
  · dsimp
    linear_combination ((1 / s2 : ℝ) : ℂ) * h1 + ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * hinv

/-- ρ_H = |H⟩⟨H| = (1/2)(I + (X+Z)/√2). -/
theorem rhoH_formula :
    Matrix.vecMulVec ketH (star ketH) = (1 / 2 : ℂ) • (PmI + Had) := by
  have hc2 : ((Real.cos (Real.pi / 8) : ℝ) : ℂ) ^ 2 = (2 + (s2 : ℂ)) / 4 := by
    exact_mod_cast cos_pi_div_eight
  have hsn2 : ((Real.sin (Real.pi / 8) : ℝ) : ℂ) ^ 2 = (2 - (s2 : ℂ)) / 4 := by
    exact_mod_cast sin_pi_div_eight
  have hcs : ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * ((Real.sin (Real.pi / 8) : ℝ) : ℂ)
      = (s2 : ℂ) / 4 := by exact_mod_cast cos_sin_pi_div_eight
  have hinv : ((1 / s2 : ℝ) : ℂ) * (s2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (ne_of_gt sqrt2_pos), Complex.ofReal_one]
  have hs2c : (s2 : ℂ) ^ 2 = 2 := by exact_mod_cast sqrt2_sq
  have hstar : ∀ x : ℝ, (starRingEnd ℂ) ((x : ℝ) : ℂ) = (x : ℂ) := fun x => Complex.conj_ofReal x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.vecMulVec_apply, ketH, PmI, Had, PmX, PmZ, Pi.star_apply,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.of_apply] <;> dsimp <;>
    simp only [hstar] <;> field_simp <;> ring_nf <;>
    simp only [show Real.pi * (1/8) = Real.pi/8 by ring] <;>
    rw [show ((s2⁻¹ : ℝ) : ℂ) = (s2 : ℂ) / 2 by
      have hr : s2⁻¹ = s2 / 2 := by
        have hne : s2 ≠ 0 := ne_of_gt sqrt2_pos
        have h1 : s2 * s2⁻¹ = 1 := mul_inv_cancel₀ hne
        have h2 : s2 ^ 2 = 2 := sqrt2_sq
        field_simp
        nlinarith [h1, h2]
      rw [hr]
      push_cast
      ring]
  · linear_combination 2 * hc2
  · linear_combination 2 * hcs
  · linear_combination 2 * hcs
  · linear_combination 2 * hsn2

/-- Bloch-vektoren til H-tilstanden er (1, 0, 1)/√2. -/
theorem bloch_H :
    rx (ketH 0) (ketH 1) = 1 / s2 ∧ ry (ketH 0) (ketH 1) = 0 ∧ rz (ketH 0) (ketH 1) = 1 / s2 := by
  have hcs := cos_sin_pi_div_eight
  have hc2 := cos_pi_div_eight
  have hsn2 := sin_pi_div_eight
  have hinv : (1 / s2) * s2 = 1 := by rw [one_div, inv_mul_cancel₀ (ne_of_gt sqrt2_pos)]
  refine ⟨?_, ?_, ?_⟩
  · simp only [rx, ketH, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im]
    have h2 : s2 * s2 = 2 := by nlinarith [sqrt2_sq]
    field_simp
    nlinarith [hcs, h2, hinv]
  · simp only [ry, ketH, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_im, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [rz, ketH, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal]
    have e : (Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) -
        Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8)) = s2 / 2 := by
      nlinarith [hc2, hsn2]
    rw [e]
    have h2 : s2 * s2 = 2 := by nlinarith [sqrt2_sq]
    have hhalf : s2 / 2 = 1 / s2 := by
      rw [div_eq_div_iff (by norm_num) (ne_of_gt sqrt2_pos)]
      nlinarith [h2]
    rw [hhalf]

/-! ### 5. F-tilstandene og polynomet z⁸ + 14z⁴ + 1 -/

/-- z_F = (1 + i)/(1 + √3) for F-retningen (1,1,1)/√3. -/
noncomputable def zF : ℂ := (1 + Complex.I) / (1 + (s3 : ℂ))

theorem one_add_s3_ne : (1 + (s3 : ℂ)) ≠ 0 := by
  intro h
  have : (s3 : ℂ) = -1 := by linear_combination h
  have hre := congrArg Complex.re this
  simp at hre
  linarith [sqrt3_pos]

theorem F_root : zF ^ 8 + 14 * zF ^ 4 + 1 = 0 := by
  have hs3 : (s3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt3_sq
  have hne := one_add_s3_ne
  have h2 : zF ^ 2 = Complex.I / (2 + (s3 : ℂ)) := by
    unfold zF
    have hne2 : (2 + (s3 : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [sqrt3_pos]
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hne) hne2]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination (2 - Complex.I) * hs3 - 2 * hs3
  have h4 : zF ^ 4 = -1 / (7 + 4 * (s3 : ℂ)) := by
    have : zF ^ 4 = (zF ^ 2) ^ 2 := by ring
    rw [this, h2, div_pow]
    have hne2 : (2 + (s3 : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [sqrt3_pos]
    have hne3 : (7 + 4 * (s3 : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [sqrt3_pos]
    rw [div_eq_div_iff (pow_ne_zero _ hne2) hne3]
    ring_nf
    simp only [Complex.I_sq]
    linear_combination (1 : ℂ) * hs3
  have h8 : zF ^ 8 = 1 / (97 + 56 * (s3 : ℂ)) := by
    have : zF ^ 8 = (zF ^ 4) ^ 2 := by ring
    rw [this, h4, div_pow]
    have hne3 : (7 + 4 * (s3 : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [sqrt3_pos]
    have hne4 : (97 + 56 * (s3 : ℂ)) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith [sqrt3_pos]
    rw [div_eq_div_iff (pow_ne_zero _ hne3) hne4]
    ring_nf
    linear_combination (-16 : ℂ) * hs3
  rw [h8, h4]
  have hsq : (7 + 4 * (s3 : ℂ)) ^ 2 = 97 + 56 * (s3 : ℂ) := by
    linear_combination (16 : ℂ) * hs3
  have hne3 : (7 + 4 * (s3 : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [sqrt3_pos]
  rw [← hsq]
  field_simp
  linear_combination (16 : ℂ) * hs3

/-- Fortegns- og konjugasjonsvarianter av z_F er også røtter. -/
theorem F_root_variants :
    ((-zF) ^ 8 + 14 * (-zF) ^ 4 + 1 = 0) ∧
    ((starRingEnd ℂ) zF ^ 8 + 14 * (starRingEnd ℂ) zF ^ 4 + 1 = 0) ∧
    ((-(starRingEnd ℂ) zF) ^ 8 + 14 * (-(starRingEnd ℂ) zF) ^ 4 + 1 = 0) := by
  have h := F_root
  refine ⟨by linear_combination h, ?_, ?_⟩
  · have := congrArg (starRingEnd ℂ) h
    simpa [map_ofNat] using this
  · have := congrArg (starRingEnd ℂ) h
    simp [map_ofNat] at this
    linear_combination this

/-! ### 6. Clifford-portenes virkning på z = β/α -/

/-- X bytter α og β, så z ↦ 1/z. -/
theorem clifford_X (α β : ℂ) (hα : α ≠ 0) (hβ : β ≠ 0) : α / β = 1 / (β / α) := by
  field_simp

/-- S sender β til iβ og lar α stå, så z ↦ i z. -/
theorem clifford_S (α β : ℂ) : (Complex.I * β) / α = Complex.I * (β / α) := by
  ring

/-- Hadamard sender (α, β) til (α + β, α − β) (opp til √2), så z ↦ (1 − z)/(1 + z). -/
theorem clifford_H (α β : ℂ) (hα : α ≠ 0) (hsum : α + β ≠ 0) :
    (α - β) / (α + β) = (1 - β / α) / (1 + β / α) := by
  field_simp

/-! ### 7. Kleins oktaederfunksjon E₇ -/

/-- Telleren 108 z⁴ (z⁴ − 1)⁴. -/
def E7num (z : ℂ) : ℂ := 108 * z ^ 4 * (z ^ 4 - 1) ^ 4

/-- Nevneren (z⁸ + 14z⁴ + 1)³. -/
def E7den (z : ℂ) : ℂ := (z ^ 8 + 14 * z ^ 4 + 1) ^ 3

/-- E₇(z) = 108 z⁴ (z⁴ − 1)⁴ / (z⁸ + 14z⁴ + 1)³. -/
noncomputable def E7 (z : ℂ) : ℂ := E7num z / E7den z

/-- Kleins identitet: (z¹² − 33z⁸ − 33z⁴ + 1)² + 108 z⁴ (z⁴ − 1)⁴ = (z⁸ + 14z⁴ + 1)³. -/
theorem klein_identity (z : ℂ) :
    (z ^ 12 - 33 * z ^ 8 - 33 * z ^ 4 + 1) ^ 2 + E7num z = E7den z := by
  simp only [E7num, E7den]
  ring

/-- Stabilisatorhjørnene z = 0, ±1, ±i er nullpunkter for telleren. -/
theorem E7_vertices :
    E7num 0 = 0 ∧ E7num 1 = 0 ∧ E7num (-1) = 0 ∧ E7num Complex.I = 0 ∧ E7num (-Complex.I) = 0 := by
  refine ⟨by simp [E7num], by simp [E7num], by norm_num [E7num], ?_, ?_⟩ <;>
    simp only [E7num] <;> ring_nf <;> norm_num [Complex.I_sq, Complex.ext_iff]

theorem E7_invariant_S (z : ℂ) : E7 (Complex.I * z) = E7 z := by
  simp only [E7, E7num, E7den]
  congr 1 <;> ring_nf <;>
    simp [show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]; ring,
      show Complex.I ^ 8 = 1 by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Complex.I_sq]; ring,
      show Complex.I ^ 12 = 1 by rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Complex.I_sq]; ring,
      show Complex.I ^ 16 = 1 by rw [show (16 : ℕ) = 2 * 8 by norm_num, pow_mul, Complex.I_sq]; ring,
      show Complex.I ^ 20 = 1 by rw [show (20 : ℕ) = 2 * 10 by norm_num, pow_mul, Complex.I_sq]; ring,
      show Complex.I ^ 24 = 1 by rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, Complex.I_sq]; ring] <;>
    ring

theorem E7_invariant_X (z : ℂ) (hz : z ≠ 0) (hd : E7den z ≠ 0) : E7 (1 / z) = E7 z := by
  have hden : E7den (1 / z) = E7den z / z ^ 24 := by
    simp only [E7den]
    field_simp
    ring
  have hnum : E7num (1 / z) = E7num z / z ^ 24 := by
    simp only [E7num]
    field_simp
    ring
  have hz24 : z ^ 24 ≠ 0 := pow_ne_zero _ hz
  rw [E7, E7, hnum, hden]
  field_simp

theorem E7_invariant_H (z : ℂ) (hz : z + 1 ≠ 0) (hd : E7den z ≠ 0) :
    E7 ((1 - z) / (1 + z)) = E7 z := by
  have hz' : (1 + z) ≠ 0 := by rwa [add_comm]
  have hnum : E7num ((1 - z) / (1 + z)) * (1 + z) ^ 24 = 4096 * E7num z := by
    simp only [E7num]
    field_simp
    ring
  have hden : E7den ((1 - z) / (1 + z)) * (1 + z) ^ 24 = 4096 * E7den z := by
    simp only [E7den]
    field_simp
    ring
  have hp : (1 + z) ^ 24 ≠ 0 := pow_ne_zero _ hz'
  have hden' : E7den ((1 - z) / (1 + z)) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hden
    exact hd (by
      have : (4096 : ℂ) * E7den z = 0 := hden.symm
      exact (mul_eq_zero.mp this).resolve_left (by norm_num))
  simp only [E7]
  rw [div_eq_div_iff hden' hd]
  apply mul_right_cancel₀ hp
  linear_combination E7den z * hnum - E7num z * hden

/-! ### 8. Twistoravbildningen Φ_{x₀} -/

/-- En twistor som fire komplekse tall (ω⁰, ω¹, π⁰, π¹). -/
abbrev Tw := Fin 4 → ℂ

/-- Φ_{x₀}(π) = (i x₀ π, π), der x₀ er en 2×2-matrise. -/
noncomputable def Phi (x0 : M2) (π : Fin 2 → ℂ) : Tw :=
  ![Complex.I * (x0.mulVec π 0), Complex.I * (x0.mulVec π 1), π 0, π 1]

/-- Felles skalering av π skalerer hele twistoren, så avbildningen er veldefinert på CP¹. -/
theorem Phi_smul (x0 : M2) (π : Fin 2 → ℂ) (l : ℂ) : Phi x0 (l • π) = l • Phi x0 π := by
  funext i
  fin_cases i <;>
    simp [Phi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] <;> ring

/-- Bildet ligger i twist-sektoren: ω = i x₀ π per definisjon. -/
theorem Phi_incidence (x0 : M2) (π : Fin 2 → ℂ) :
    Phi x0 π 0 = Complex.I * x0.mulVec π 0 ∧ Phi x0 π 1 = Complex.I * x0.mulVec π 1 ∧
    Phi x0 π 2 = π 0 ∧ Phi x0 π 3 = π 1 := by
  simp [Phi]

/-- Injaktivitet: hvis Φ(π) = λ Φ(π′), så er π = λ π′. Ulike punkter på CP¹ gir derfor ulike projektive twistorer. -/
theorem Phi_injective (x0 : M2) (π π' : Fin 2 → ℂ) (l : ℂ) (h : Phi x0 π = l • Phi x0 π') :
    π = l • π' := by
  funext i
  fin_cases i
  · have := congrFun h 2
    simpa [Phi, Pi.smul_apply, smul_eq_mul] using this
  · have := congrFun h 3
    simpa [Phi, Pi.smul_apply, smul_eq_mul] using this

/-- Surjektivitet inn på twist-sektoren: enhver twistor som oppfyller insidensrelasjonen er Φ(π) for π = (Z², Z³). -/
theorem Phi_surjective (x0 : M2) (Z : Tw)
    (h0 : Z 0 = Complex.I * x0.mulVec ![Z 2, Z 3] 0)
    (h1 : Z 1 = Complex.I * x0.mulVec ![Z 2, Z 3] 1) :
    Phi x0 ![Z 2, Z 3] = Z := by
  funext i
  fin_cases i <;> simp [Phi, h0, h1]

/-! ### 9. Faseporter, ekko og spinorfortegn -/

noncomputable def Pg (φ : ℝ) : M2 := !![1, 0; 0, Complex.exp (Complex.I * φ)]

theorem Pg_conj_Z (φ : ℝ) : Pg φ * PmZ * (Pg φ).conjTranspose = PmZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pg, PmZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    ring_nf
  all_goals simp [← Complex.exp_conj, ← Complex.exp_add]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

theorem Pg_conj_X (φ : ℝ) :
    Pg φ * PmX * (Pg φ).conjTranspose =
      (Real.cos φ : ℂ) • PmX + (Real.sin φ : ℂ) • PmY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pg, PmX, PmY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.exp_mul_I, ← Complex.exp_conj] <;>
    ring_nf <;>
    first
    | (rw [show -(Complex.I * (φ : ℂ)) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]; push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring)
    | (rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I]; ring)
  all_goals ring_nf
  all_goals (try simp [Complex.conj_ofReal])
  all_goals (try rw [Complex.exp_mul_I])
  all_goals (try simp [Complex.conj_ofReal, ← Complex.ofReal_cos, ← Complex.ofReal_sin])
  all_goals ring

/-- Ekko: X P(ε) X = e^{iε} P(−ε). -/
theorem echo_X (ε : ℝ) : PmX * Pg ε * PmX = Complex.exp (Complex.I * ε) • Pg (-ε) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pg, PmX, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  all_goals (try rw [Complex.ofReal_neg])
  all_goals (try field_simp)
  all_goals (try rw [← Complex.exp_add])
  all_goals ring_nf
  all_goals simp

/-- P(ε) · X P(ε) X = e^{iε} I. -/
theorem echo_cancel (ε : ℝ) : Pg ε * (PmX * Pg ε * PmX) = Complex.exp (Complex.I * ε) • PmI := by
  rw [echo_X]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Pg, PmI, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  all_goals (try rw [Complex.ofReal_neg])
  all_goals (try rw [← Complex.exp_add])
  all_goals ring_nf
  all_goals simp

/-- Spinorrotasjon U(φ) = diag(e^{−iφ/2}, e^{iφ/2}). -/
noncomputable def Uspin (φ : ℝ) : M2 :=
  !![Complex.exp (-Complex.I * φ / 2), 0; 0, Complex.exp (Complex.I * φ / 2)]

theorem Uspin_two_pi : Uspin (2 * Real.pi) = -PmI := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Uspin, PmI] <;> push_cast
  · -- e^{−iπ} = −1
    rw [show -(Complex.I * (2 * (Real.pi : ℂ))) / 2 = -(Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · rw [show Complex.I * (2 * (Real.pi : ℂ)) / 2 = Real.pi * Complex.I by push_cast; ring]
    rw [Complex.exp_pi_mul_I]

theorem Uspin_four_pi : Uspin (4 * Real.pi) = PmI := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Uspin, PmI] <;> push_cast
  · rw [show -(Complex.I * (4 * (Real.pi : ℂ))) / 2 = -(2 * Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_two_pi_mul_I]
    norm_num
  · rw [show Complex.I * (4 * (Real.pi : ℂ)) / 2 = 2 * Real.pi * Complex.I by push_cast; ring]
    rw [Complex.exp_two_pi_mul_I]

/-! ### 10. Möbius-stripen -/

/-- (u, v) ∼ (u + 2πk, (−1)^k v). -/
def mobiusRel (p q : ℝ × ℝ) : Prop :=
  ∃ k : ℤ, q.1 = p.1 + 2 * Real.pi * k ∧ q.2 = (-1 : ℝ) ^ k * p.2

theorem mobiusRel_refl (p : ℝ × ℝ) : mobiusRel p p := by
  refine ⟨0, by simp, by simp⟩

theorem mobiusRel_symm {p q : ℝ × ℝ} (h : mobiusRel p q) : mobiusRel q p := by
  obtain ⟨k, hk1, hk2⟩ := h
  refine ⟨-k, ?_, ?_⟩
  · rw [hk1]; push_cast; ring
  · have hsign : (-1 : ℝ) ^ (-k) * (-1 : ℝ) ^ k = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
    calc p.2 = ((-1 : ℝ) ^ (-k) * (-1 : ℝ) ^ k) * p.2 := by rw [hsign, one_mul]
      _ = (-1 : ℝ) ^ (-k) * q.2 := by rw [hk2]; ring

theorem mobiusRel_trans {p q r : ℝ × ℝ} (h1 : mobiusRel p q) (h2 : mobiusRel q r) : mobiusRel p r := by
  obtain ⟨k, hk1, hk2⟩ := h1
  obtain ⟨l, hl1, hl2⟩ := h2
  refine ⟨k + l, ?_, ?_⟩
  · rw [hl1, hk1]; push_cast; ring
  · rw [hl2, hk2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring

def mobiusSetoid : Setoid (ℝ × ℝ) where
  r := mobiusRel
  iseqv := ⟨mobiusRel_refl, mobiusRel_symm, mobiusRel_trans⟩

/-- Forskyvning F_δ[u, v] = [u + δ, v] er veldefinert på kvotienten. -/
theorem shift_welldefined (δ : ℝ) {p q : ℝ × ℝ} (h : mobiusRel p q) :
    mobiusRel (p.1 + δ, p.2) (q.1 + δ, q.2) := by
  obtain ⟨k, hk1, hk2⟩ := h
  exact ⟨k, by simp [hk1]; ring, hk2⟩

/-- Én runde: [u + 2π, v] = [u, −v]. -/
theorem one_lap (u v : ℝ) : mobiusRel (u + 2 * Real.pi, v) (u, -v) := by
  refine ⟨-1, ?_, ?_⟩
  · push_cast; ring
  · norm_num

/-- To runder gir identiteten: [u + 4π, v] = [u, v]. -/
theorem two_laps (u v : ℝ) : mobiusRel (u + 4 * Real.pi, v) (u, v) := by
  refine ⟨-2, ?_, ?_⟩
  · push_cast; ring
  · norm_num

/-- Fikspunkter: F_δ[u,v] = [u,v] hvis og bare hvis det finnes k med δ = 2πk og v = (−1)^k v. -/
theorem fixed_iff (δ u v : ℝ) :
    mobiusRel (u + δ, v) (u, v) ↔ ∃ k : ℤ, δ = 2 * Real.pi * k ∧ v = (-1 : ℝ) ^ k * v := by
  constructor
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨-k, ?_, ?_⟩
    · push_cast at hk1 ⊢; linarith
    · have : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
        rw [zpow_neg]
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have : k + k = 2 * k := by ring
        rw [this, zpow_mul]
        norm_num
      rw [this]; exact hk2
  · rintro ⟨k, hk1, hk2⟩
    refine ⟨-k, ?_, ?_⟩
    · rw [hk1]; push_cast; ring
    · have : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
        rw [zpow_neg]
        symm
        apply eq_inv_of_mul_eq_one_left
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        have : k + k = 2 * k := by ring
        rw [this, zpow_mul]
        norm_num
      rw [this]; exact hk2

/-- Hvis δ = 4πm, er alle punkter faste. -/
theorem fixed_even (m : ℤ) (u v : ℝ) : mobiusRel (u + 4 * Real.pi * m, v) (u, v) := by
  refine ⟨-(2 * m), ?_, ?_⟩
  · push_cast; ring
  · rw [zpow_neg, zpow_mul]
    norm_num

/-- Hvis δ = 2π(2m+1), er [u+δ, v] = [u, v] nøyaktig når v = 0. -/
theorem fixed_odd (m : ℤ) (u v : ℝ) :
    mobiusRel (u + 2 * Real.pi * (2 * m + 1), v) (u, v) ↔ v = 0 := by
  constructor
  · rintro ⟨k, hk1, hk2⟩
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hk : k = -(2 * m + 1) := by
      have : (2 * Real.pi) * (k : ℝ) = -((2 * Real.pi) * ((2 * m + 1 : ℤ) : ℝ)) := by
        simp only [Prod.fst] at hk1
        push_cast at hk1 ⊢
        linarith
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hk' : (k : ℝ) = -((2 * m + 1 : ℤ) : ℝ) := by
        apply mul_left_cancel₀ h2pi
        linarith
      exact_mod_cast hk'
    rw [hk] at hk2
    have hodd : (-1 : ℝ) ^ (-(2 * m + 1)) = -1 := by
      rw [zpow_neg, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hodd] at hk2
    linarith
  · intro hv
    refine ⟨-(2 * m + 1), ?_, ?_⟩
    · push_cast; ring
    · rw [hv]; ring

/-- Hvis δ ikke er et helt multiplum av 2π, finnes ingen fikspunkter. -/
theorem fixed_none (δ : ℝ) (h : ∀ k : ℤ, δ ≠ 2 * Real.pi * k) (u v : ℝ) :
    ¬ mobiusRel (u + δ, v) (u, v) := by
  intro hr
  obtain ⟨k, hk, _⟩ := (fixed_iff δ u v).mp hr
  exact h k hk

/-! ### Aksioer -/
#print axioms bloch_unit
#print axioms stereographic
#print axioms pauli_sq
#print axioms purity
#print axioms depol_equiv
#print axioms depol_bloch
#print axioms ketH_eigen
#print axioms rhoH_formula
#print axioms bloch_H
#print axioms F_root
#print axioms klein_identity
#print axioms E7_vertices
#print axioms E7_invariant_S
#print axioms E7_invariant_X
#print axioms E7_invariant_H
#print axioms Phi_smul
#print axioms Phi_injective
#print axioms Phi_surjective
#print axioms Pg_conj_Z
#print axioms Pg_conj_X
#print axioms echo_cancel
#print axioms Uspin_two_pi
#print axioms Uspin_four_pi
#print axioms fixed_iff
#print axioms fixed_even
#print axioms fixed_odd
#print axioms fixed_none
#print axioms one_lap
#print axioms two_laps
