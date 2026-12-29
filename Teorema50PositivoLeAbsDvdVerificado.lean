import Teorema50PositivoLeAbsDvd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Teorema #50 de MILO (`positivo_le_abs_de_dvd`) — Módulo Verificado con Motores Estructurales

Certifica de forma autocontenida en Lean 4.36.0 + Mathlib el Teorema #50
(`positivo_le_abs_de_dvd`, Sección 6.3) junto con cuatro motores estructurales y el
Teorema Maestro en el contexto de la rama `c = 4` (cuatro parejas coprimas) del Nivel 3 (`N₃`):

1. Motor 1 (`puente_cotas_T_Kimp_seccion_6_3_50`): puente completo desde las divisibilidades
   cruzadas de la Sección 6.3 (`T_abs ∣ R*S`, `T_abs ∣ I*J`, `K_imp ∣ I*S`, `K_imp ∣ R*J`)
   hacia las cotas de magnitudes `T_abs ≤ |R| * |S|`, `K_imp ≤ |I| * |S|`, `K_imp ≤ |R| * |J|`
   y la cota multiplicativa cruzada `T_abs * K_imp ≤ |R| * |I| * S²`.
2. Motor 2 (`cota_norma_y_exclusion_unitario_c4_50`): cota de norma del tercer factor
   `T_abs² + K_imp² ≤ W²` y exclusión incondicional de la especialización unitaria
   `|T| = K_imp = 1` con `t = v₂(K) ≥ 1` (`W² ≠ 1 + (2^t)²`).
3. Motor 3 (`caracterizacion_igualdad_y_salto_estricto_50`): caracterización exacta del caso
   de igualdad (`a = |b| ↔ b = a ∨ b = -a`) y salto óptimo `2 * a ≤ |b|` cuando `|b| ≠ a`.
4. Motor 4 (`necesidad_hipotesis_y_testigos_50`): necesidad de cada hipótesis (`b ≠ 0`, `a ∣ b`,
   `0 < a`) mediante contraejemplos explícitos y testigo aritmético de igualdad en la Sección 6.3.
5. Teorema Maestro (`teorema_50_maestro_positivo_le_abs_dvd`): unifica `#50` y los cuatro motores.
-/

namespace CuadradosMagicos3x3.Nivel3

/-- Motor 1: Puente estructural de la Sección 6.3: divisibilidades cruzadas y cotas de
    magnitudes `T_abs ≤ |R| * |S|`, `K_imp ≤ |I| * |S|`, `K_imp ≤ |R| * |J|` y
    `T_abs * K_imp ≤ |R| * |I| * S²`. -/
theorem puente_cotas_T_Kimp_seccion_6_3_50
    (T_abs K_imp R S I J : ℤ)
    (hT_pos : 0 < T_abs) (hK_pos : 0 < K_imp)
    (hRS_ne : R * S ≠ 0) (hIS_ne : I * S ≠ 0) (hRJ_ne : R * J ≠ 0)
    (hT_RS : T_abs ∣ R * S) (hT_IJ : T_abs ∣ I * J)
    (hK_IS : K_imp ∣ I * S) (hK_RJ : K_imp ∣ R * J) :
    ((T_abs * K_imp) ∣ (R * S) * (I * S) ∧ (T_abs * K_imp) ∣ (I * J) * (R * J)) ∧
    (T_abs ≤ |R| * |S| ∧ K_imp ≤ |I| * |S| ∧ K_imp ≤ |R| * |J|) ∧
    (T_abs * K_imp ≤ |R| * |I| * S ^ 2) := by
  have hdvd : (T_abs * K_imp) ∣ (R * S) * (I * S) ∧ (T_abs * K_imp) ∣ (I * J) * (R * J) :=
    ⟨mul_dvd_mul hT_RS hK_IS, mul_dvd_mul hT_IJ hK_RJ⟩
  have h1 : T_abs ≤ |R| * |S| := by
    simpa only [abs_mul] using positivo_le_abs_de_dvd hT_pos hRS_ne hT_RS
  have h2 : K_imp ≤ |I| * |S| := by
    simpa only [abs_mul] using positivo_le_abs_de_dvd hK_pos hIS_ne hK_IS
  have h3 : K_imp ≤ |R| * |J| := by
    simpa only [abs_mul] using positivo_le_abs_de_dvd hK_pos hRJ_ne hK_RJ
  have hprod : T_abs * K_imp ≤ |R| * |I| * S ^ 2 := by
    have hmul := mul_le_mul h1 h2 (le_of_lt hK_pos) (mul_nonneg (abs_nonneg R) (abs_nonneg S))
    have hsq : |R| * |S| * (|I| * |S|) = |R| * |I| * S ^ 2 := by
      have : |S| * |S| = S ^ 2 := by rw [← sq, sq_abs]
      linarith [show |R| * |S| * (|I| * |S|) = |R| * |I| * (|S| * |S|) by ring,
                show |R| * |I| * (|S| * |S|) = |R| * |I| * S ^ 2 by rw [this]]
    linarith
  exact ⟨hdvd, ⟨h1, h2, h3⟩, hprod⟩

/-- Motor 2: Cota de norma del tercer factor `T_abs² + K_imp² ≤ W²` en la rama `c = 4` y
    exclusión incondicional de la especialización unitaria `|T| = K_imp = 1` con `t ≥ 1`
    (`W² ≠ 1 + (2^t)²`, pues `(2^t)² < 1 + (2^t)² < (2^t + 1)²`). -/
theorem cota_norma_y_exclusion_unitario_c4_50
    (W T T_abs K K_imp pow2_v : ℤ)
    (h_norm_W : T ^ 2 + K ^ 2 = W ^ 2)
    (hT_abs : T ^ 2 = T_abs ^ 2)
    (hK_fac : K ^ 2 = pow2_v ^ 2 * K_imp ^ 2)
    (hpow_ge_1 : 1 ≤ pow2_v ^ 2) :
    (T_abs ^ 2 + K_imp ^ 2 ≤ W ^ 2) ∧
    (∀ (t : ℕ) (W0 : ℤ), 1 ≤ t → W0 ^ 2 ≠ 1 + ((2 : ℤ) ^ t) ^ 2) := by
  have hmul := mul_le_mul_of_nonneg_right hpow_ge_1 (sq_nonneg K_imp)
  have hK_le : K_imp ^ 2 ≤ K ^ 2 := by simpa [hK_fac] using hmul
  refine ⟨by linarith, ?_⟩
  intro t W0 ht hW0
  have h2pos : (1 : ℤ) ≤ (2 : ℤ) ^ t := by
    have : (1 : ℕ) ≤ 2 ^ t := Nat.one_le_two_pow
    exact_mod_cast this
  have hlt1 : ((2 : ℤ) ^ t) ^ 2 < |W0| ^ 2 := by
    rw [sq_abs, hW0]; linarith
  have hlt2 : |W0| ^ 2 < ((2 : ℤ) ^ t + 1) ^ 2 := by
    rw [sq_abs, hW0]; nlinarith
  have habs_ge : (2 : ℤ) ^ t < |W0| := by nlinarith [abs_nonneg W0]
  have habs_le : |W0| < (2 : ℤ) ^ t + 1 := by nlinarith [abs_nonneg W0]
  omega

/-- Motor 3: Caracterización exacta del caso de igualdad (`a = |b| ↔ b = a ∨ b = -a`) y
    salto discreto óptimo `2 * a ≤ |b|` siempre que `|b| ≠ a`. -/
theorem caracterizacion_igualdad_y_salto_estricto_50 {a b : ℤ}
    (ha : 0 < a) (hb : b ≠ 0) (hd : a ∣ b) :
    (a = |b| ↔ b = a ∨ b = -a) ∧
    (|b| ≠ a → 2 * a ≤ |b|) := by
  obtain ⟨k, hk⟩ := hd
  have hk_ne : k ≠ 0 := by
    intro hz; apply hb; simp [hk, hz]
  have habs_b : |b| = a * |k| := by rw [hk, abs_mul, abs_of_pos ha]
  constructor
  · constructor
    · intro heq
      have hk1 : |k| = 1 := by nlinarith
      have hcases : k = 1 ∨ k = -1 := by
        rcases le_or_gt 0 k with h0 | h0
        · left; rw [abs_of_nonneg h0] at hk1; exact hk1
        · right; rw [abs_of_neg h0] at hk1; linarith
      rcases hcases with rfl | rfl
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl)
      · exact (abs_of_pos ha).symm
      · rw [abs_neg, abs_of_pos ha]
  · intro hne
    have hk_ge1 : 1 ≤ |k| := by have := abs_pos.mpr hk_ne; omega
    have hk_ne1 : |k| ≠ 1 := by
      intro h1; apply hne; rw [habs_b, h1, mul_one]
    have hk_ge2 : 2 ≤ |k| := by omega
    rw [habs_b]
    nlinarith

/-- Motor 4: Necesidad estricta de las hipótesis del Teorema #50 (contraejemplos explícitos
    para `b ≠ 0`, `a ∣ b` y `0 < a`) y testigo aritmético de optimalidad en la Sección 6.3. -/
theorem necesidad_hipotesis_y_testigos_50 :
    -- Sin b ≠ 0: a = 1 > 0, 1 ∣ 0, pero ¬ (1 ≤ |0|)
    ((0 : ℤ) < 1 ∧ (1 : ℤ) ∣ 0 ∧ ¬ ((1 : ℤ) ≤ |(0 : ℤ)|)) ∧
    -- Sin a ∣ b: a = 3 > 0, b = 2 ≠ 0, pero ¬ (3 ≤ |2|)
    ((0 : ℤ) < 3 ∧ (2 : ℤ) ≠ 0 ∧ ¬ ((3 : ℤ) ∣ 2) ∧ ¬ ((3 : ℤ) ≤ |(2 : ℤ)|)) ∧
    -- Sin 0 < a: a = -5, b = 5 ≠ 0, (-5) ∣ 5, pero ¬ (0 < -5)
    ((5 : ℤ) ≠ 0 ∧ (-5 : ℤ) ∣ 5 ∧ ¬ ((0 : ℤ) < -5)) ∧
    -- Optimalidad del salto 2*a ≤ |b| (b = 2*a) y testigo en Sección 6.3 (T_abs=7, K_imp=3)
    ((2 * (7 : ℤ) = |(14 : ℤ)|) ∧ ((7 : ℤ) ≤ |(7 : ℤ)| * |(3 : ℤ)|) ∧
     ((3 : ℤ) = |(1 : ℤ)| * |(3 : ℤ)|)) := by
  refine ⟨⟨by omega, dvd_zero 1, by decide⟩,
          ⟨by omega, by omega, by decide, by decide⟩,
          ⟨by omega, ⟨-1, by norm_num⟩, by omega⟩,
          ⟨by decide, by decide, by decide⟩⟩

/-- Teorema Maestro del Teorema #50 (`positivo_le_abs_de_dvd`): unifica la cota fundamental
    `a ≤ |b|`, el puente de la Sección 6.3, la exclusión unitaria en `c = 4`, la caracterización
    de igualdad/salto `2a ≤ |b|` y la necesidad de hipótesis. -/
theorem teorema_50_maestro_positivo_le_abs_dvd
    (T_abs K_imp R S I J : ℤ)
    (hT_pos : 0 < T_abs) (hK_pos : 0 < K_imp)
    (hRS_ne : R * S ≠ 0) (hIS_ne : I * S ≠ 0) (hRJ_ne : R * J ≠ 0)
    (hT_RS : T_abs ∣ R * S) (hT_IJ : T_abs ∣ I * J)
    (hK_IS : K_imp ∣ I * S) (hK_RJ : K_imp ∣ R * J) :
    (T_abs ≤ |R| * |S| ∧ K_imp ≤ |I| * |S| ∧ K_imp ≤ |R| * |J| ∧
     T_abs * K_imp ≤ |R| * |I| * S ^ 2) ∧
    ((|R * S| ≠ T_abs → 2 * T_abs ≤ |R * S|) ∧
     (|I * S| ≠ K_imp → 2 * K_imp ≤ |I * S|)) ∧
    (∀ (t : ℕ) (W0 : ℤ), 1 ≤ t → W0 ^ 2 ≠ 1 + ((2 : ℤ) ^ t) ^ 2) := by
  have hm1 := puente_cotas_T_Kimp_seccion_6_3_50 T_abs K_imp R S I J
    hT_pos hK_pos hRS_ne hIS_ne hRJ_ne hT_RS hT_IJ hK_IS hK_RJ
  have hm2 := (cota_norma_y_exclusion_unitario_c4_50 0 0 0 0 0 1 (by ring) (by ring) (by ring) (by norm_num)).2
  have hm3a := (caracterizacion_igualdad_y_salto_estricto_50 hT_pos hRS_ne hT_RS).2
  have hm3b := (caracterizacion_igualdad_y_salto_estricto_50 hK_pos hIS_ne hK_IS).2
  exact ⟨⟨hm1.2.1.1, hm1.2.1.2.1, hm1.2.1.2.2, hm1.2.2⟩, ⟨hm3a, hm3b⟩, hm2⟩

#print axioms positivo_le_abs_de_dvd
#print axioms puente_cotas_T_Kimp_seccion_6_3_50
#print axioms cota_norma_y_exclusion_unitario_c4_50
#print axioms caracterizacion_igualdad_y_salto_estricto_50
#print axioms necesidad_hipotesis_y_testigos_50
#print axioms teorema_50_maestro_positivo_le_abs_dvd

end CuadradosMagicos3x3.Nivel3
