# Teorema #50 de MILO (`CuadradosMagicos3x3.Nivel3.positivo_le_abs_de_dvd`)

**Cota de magnitud por divisibilidad positiva, puente de cotas en la rama $c = 4$ y exclusión unitaria en el Nivel 3**  
*Positive-divisor magnitude bound, cross-divisibility bridge in the $c = 4$ branch, and unitary exclusion at Level 3*

- **Autor / Author:** Guillermo Antonio Rojas Avilés — MILO (Honda, Tolima, Colombia) · <https://cuadradosmagicos3x3.com/>
- **Fecha / Date:** 28 de diciembre de 2026
- **Índice Maestro MILO:** Teorema `#50` (`FORMAL_N3/AuditoriaNivel3_Seccion6_3.lean`, Sección 6.3, líneas 16–26)
- **Verificación formal / Formal verification:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, axiomas estándar únicamente)

---

## Resumen científico (Español)

Este paquete certifica de forma autocontenida y verificada a máquina el **Teorema `#50`** del Proyecto MILO (`positivo_le_abs_de_dvd`), ubicado en la Sección 6.3 del Nivel 3 ($N_3$, rama $c = 4$ de cuatro parejas coprimas dentro del problema $9/9$ estrictamente positivo $+z^2 > 0$):

1. **Cota fundamental por divisibilidad positiva (`positivo_le_abs_de_dvd`, Teorema `#50`):** para cualesquiera $a, b \in \mathbb{Z}$, si $0 < a$, $b \neq 0$ y $a \mid b$, entonces $a \le |b|$.
2. **Puente estructural de la Sección 6.3 (Motor 1):** desde $T_{\mathrm{abs}} \mid RS$, $T_{\mathrm{abs}} \mid IJ$, $K_{\mathrm{imp}} \mid IS$, $K_{\mathrm{imp}} \mid RJ$ (con productos no nulos y $T_{\mathrm{abs}}, K_{\mathrm{imp}} > 0$), certifica $(T_{\mathrm{abs}} K_{\mathrm{imp}}) \mid (RS)(IS)$, $(T_{\mathrm{abs}} K_{\mathrm{imp}}) \mid (IJ)(RJ)$, las cotas $T_{\mathrm{abs}} \le |R||S|$, $K_{\mathrm{imp}} \le |I||S|$, $K_{\mathrm{imp}} \le |R||J|$ y la cota cruzada $T_{\mathrm{abs}} K_{\mathrm{imp}} \le |R||I|S^2$.
3. **Cota de norma y exclusión unitaria en $c = 4$ (Motor 2):** certifica $T_{\mathrm{abs}}^2 + K_{\mathrm{imp}}^2 \le W^2$ y la imposibilidad incondicional $W_0^2 \neq 1 + (2^t)^2$ para todo $t \ge 1$ y todo $W_0 \in \mathbb{Z}$, descartando $|T| = K_{\mathrm{imp}} = 1$.
4. **Caracterización de igualdad y salto discreto óptimo (Motor 3):** $a = |b| \iff b = a \lor b = -a$, y si $|b| \neq a$ entonces $2a \le |b|$.
5. **Necesidad de hipótesis y testigos (Motor 4):** contraejemplos explícitos para cada hipótesis (`(1, 0)`, `(3, 2)`, `(-5, 5)`) y testigos de optimalidad (`(7, 14)` y la tupla `(7, 3, 21, 1, 3, 7)` de la Sección 6.3).

### Delimitación honesta del alcance
Este paquete certifica incondicionalmente el Teorema `#50` y sus cuatro motores estructurales sobre la Sección 6.3 (rama $c = 4$ de $N_3$). **No** formaliza aquí el descenso por $2$-isogenía sobre $y^2 = x(x+1)(x+5)$ que cierra globalmente $c = 4$, ni constituye el cierre global de $N_3$ ni del problema general $9/9$ para $\omega(E) \ge 4$.

---

## Scientific Summary (English)

This standalone package formally certifies **Theorem `#50`** (`CuadradosMagicos3x3.Nivel3.positivo_le_abs_de_dvd`, Section 6.3) of the MILO project in Lean `4.36.0` + Mathlib within the **strictly positive** $9/9$ magic square of squares framework ($+z^2 > 0$, Level 3 / $N_3$, $c = 4$ branch):

1. Every positive integer divisor $a > 0$ of a nonzero integer $b \neq 0$ satisfies $a \le |b|$.
2. Section 6.3 bridge deriving $T_{\mathrm{abs}} \le |R||S|$, $K_{\mathrm{imp}} \le |I||S|$, $K_{\mathrm{imp}} \le |R||J|$, and $T_{\mathrm{abs}} K_{\mathrm{imp}} \le |R||I|S^2$ from cross-divisibilities.
3. Norm bound $T_{\mathrm{abs}}^2 + K_{\mathrm{imp}}^2 \le W^2$ and unconditional exclusion $W_0^2 \neq 1 + (2^t)^2$ for all $t \ge 1$ (ruling out $|T| = K_{\mathrm{imp}} = 1$).
4. Sharp equality characterization ($a = |b| \iff b = \pm a$), strict jump $2a \le |b|$ when $|b| \neq a$, and explicit counterexamples proving independence of all hypotheses.

**Honest scope delimitation:** This theorem and its four structural engines certify the divisibility-to-magnitude bridge and unitary exclusion in Section 6.3; they do not formalize the elliptic $2$-isogeny descent on $y^2 = x(x+1)(x+5)$, nor do they close $N_3$ globally or the general $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos / 12 files)

| # | Archivo | Descripción |
|---|---|---|
| 1 | `Articulo_Cientifico_Teorema_50.pdf` | Artículo científico compilado (A4, MiKTeX) |
| 2 | `Articulo_Cientifico_Teorema_50.tex` | Fuente LaTeX del artículo científico |
| 3 | `Demostracion_Completa_Teorema_50.pdf` | Demostración completa paso a paso (A4, MiKTeX) |
| 4 | `Demostracion_Completa_Teorema_50.tex` | Fuente LaTeX de la demostración completa |
| 5 | `README.md` | Documentación científica bilingüe (ES/EN) |
| 6 | `Teorema50PositivoLeAbsDvd.lean` | Extracto puro del Teorema `#50` (`positivo_le_abs_de_dvd`, Lean 4.36.0) |
| 7 | `Teorema50PositivoLeAbsDvdVerificado.lean` | Módulo verificado con 4 motores + Teorema Maestro + `#print axioms` |
| 8 | `VERIFICACION_FINAL_LEAN.txt` | Certificado consolidado de auditoría Lean 4, SymPy y MiKTeX |
| 9 | `verificacion_lean_registro.txt` | Registro crudo de compilación serial y `#print axioms` |
| 10 | `lakefile.lean` | Configuración del paquete Lake (`Teorema50PositivoLeAbsDvd`) |
| 11 | `lake-manifest.json` | Manifiesto exacto de dependencias Mathlib v4.36.0 |
| 12 | `lean-toolchain` | Versión fijada del compilador (`leanprover/lean4:v4.36.0`) |
