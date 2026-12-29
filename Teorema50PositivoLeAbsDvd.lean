import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# Teorema #50 del Índice Maestro de MILO — Extracto puro (`positivo_le_abs_de_dvd`)

Fuente exacta en el proyecto MILO:
`FORMAL_N3/AuditoriaNivel3_Seccion6_3.lean`, líneas 16–26 (Sección 6.3,
`CuadradosMagicos3x3.Nivel3.positivo_le_abs_de_dvd`).

Nota: en el archivo fuente la declaración lleva visibilidad `private` (auxiliar del bloque
de la Sección 6.3); en este extracto autocontenido se expone públicamente con exactamente
el mismo tipo y demostración para permitir su importación y auditoría por `#print axioms`.
-/

namespace CuadradosMagicos3x3.Nivel3

/-- **Teorema #50 del Índice Maestro de MILO (`positivo_le_abs_de_dvd`):**
Todo divisor entero positivo `a > 0` de un entero no nulo `b ≠ 0` satisface `a ≤ |b|`. -/
theorem positivo_le_abs_de_dvd {a b : ℤ}
    (ha : 0 < a) (hb : b ≠ 0) (hd : a ∣ b) : a ≤ |b| := by
  obtain ⟨k, hk⟩ := hd
  have hn : k ≠ 0 := by
    intro hz
    apply hb
    simp [hk, hz]
  have hpos : 0 < |k| := abs_pos.mpr hn
  have hone : 1 ≤ |k| := by omega
  rw [hk, abs_mul, abs_of_pos ha]
  simpa using mul_le_mul_of_nonneg_left hone (le_of_lt ha)

#print axioms positivo_le_abs_de_dvd

end CuadradosMagicos3x3.Nivel3
