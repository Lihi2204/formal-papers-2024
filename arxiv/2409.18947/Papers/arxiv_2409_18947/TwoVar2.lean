module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18947.TwoVar

/-!
# Two-Generator Two-Variable Skew PBW Extensions (Section 4.1)

Formalizes Proposition 4.1 and Theorem 4.2 of
Andrés Rubiano and Armando Reyes, *Smooth geometry of skew PBW extensions over commutative
polynomial rings I* (`arXiv:2409.18947v1`):

- `IsTwoVar2Table4Valid`: cases `(a)–(p)` of Table 4 (`L1630–1674`), repairing the five printed
  typos in `(d₂)` (`c_{1,2} = a_{211}⁻¹`), `(e₂)` (`c_{1,2} = a_{222}⁻¹`), `(g₂)`
  (`b_{21} = -a_{111}⁻¹ b_{11}` and `q_{1,2}^{(0)} = 0 ∨ c_{1,2} = 1`), `(j₂)`
  (`b_{12} = -a_{222}⁻¹ b_{22}` and `q_{1,2}^{(0)} = 0 ∨ c_{1,2} = 1`), and `(k₂)`
  (`c_{1,2} = a_{222}⁻¹`).
- `twoVar2_conds_iff`: exact scalar characterization of `TwoVarNuTConds ∧ TwoVarNuXConds` at
  `n = 2`.
- `twoVar2_table4_auto_and_comm` (Proposition 4.1) and `twoVar2_table4_isDifferentiallySmooth`
  (Theorem 4.2).

## Formalization Notes

See `Papers.arxiv_2409_18947.ErrataTable4` and `Papers/arxiv_2409_18947/README.md` for
counterexamples showing the necessity of the five Table 4 repairs above.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus MvPolynomial SkewPBW

section Prop41Thm42

/-- Valid cases `(a)–(p)` of Table 4 (`L1630–1674`) in Proposition 4.1 (`\ref{autoSkewPBW22}`),
with the five printed typos in `(d₂)`, `(e₂)`, `(g₂)`, `(j₂)`, and `(k₂)` repaired. -/
def IsTwoVar2Table4Valid {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) : Prop :=
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((c 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
     (c 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0) ∨
     (c 0 1 = 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0) ∨
     (p 0 = 0 ∧ p 1 = 0 ∧ (c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
     ((c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧
       p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧ p 1 = 0) ∨
     ((c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = b 1 1 ∧
       p 0 = 0 ∧ p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)) ∨
     ((c 0 1 : k) ≠ 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧ b 1 0 = b 1 1 ∧
       q0 0 1 = qk 0 1 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧
       p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧
       p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
       (b 1 1 = 0 ∨ qk 0 1 0 = 0)) ∨
     (p 0 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ c 0 1 = a 0 0 ∧
       p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
       (b 1 0 = 0 ∨ qk 0 1 0 = 0)) ∨
     (p 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ c 0 1 = a 0 1 ∧
       p 1 = b 1 0 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
       (b 0 1 = 0 ∨ qk 0 1 1 = 0)) ∨
     (p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ c 0 1 = (a 1 0)⁻¹ ∧
       p 0 = b 0 1 * qk 0 1 1 / ((c 0 1 : k) - 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
       (b 0 0 = 0 ∨ qk 0 1 1 = 0)) ∨
     (p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ c 0 1 = (a 1 1)⁻¹ ∧
       p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0) ∨
     (p 0 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
       a 0 0 = a 0 1 ∧ c 0 1 = a 0 0))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    ((q0 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
     (a 0 0 = (a 1 0)⁻¹ ∧ b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0 ∧
       (q0 0 1 = 0 ∨ c 0 1 = 1)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 0 1 = 0) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 0 0 = 0 ∧ b 1 1 = 0) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    ((q0 0 1 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
     (a 1 1 = (a 0 1)⁻¹ ∧ b 0 1 = -(((a 1 1)⁻¹ : kˣ) : k) * b 1 1 ∧
       (q0 0 1 = 0 ∨ c 0 1 = 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0) ∨
     (p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
       a 1 0 = a 1 1 ∧ c 0 1 = (a 1 1)⁻¹))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    b 0 0 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    b 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    b 1 0 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    b 1 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    ((q0 0 1 = 0 ∧
       b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1) ∧
       b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
     (q0 0 1 = 0 ∧ a 1 0 = (a 0 0)⁻¹ ∧
       b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1) ∧
       b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0) ∨
     (a 1 0 = (a 0 0)⁻¹ ∧ a 0 1 = (a 1 1)⁻¹ ∧
       b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0 ∧
       b 0 1 = -(((a 1 1)⁻¹ : kˣ) : k) * b 1 1 ∧
       (c 0 1 = 1 ∨ q0 0 1 = 0))))

theorem isTwoVar2Table4Valid_def {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsTwoVar2Table4Valid a b p c q0 qk =
      (((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((c 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         (c 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0) ∨
         (c 0 1 = 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0) ∨
         (p 0 = 0 ∧ p 1 = 0 ∧ (c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         ((c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧
           p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧ p 1 = 0) ∨
         ((c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = b 1 1 ∧
           p 0 = 0 ∧ p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)) ∨
         ((c 0 1 : k) ≠ 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧ b 1 0 = b 1 1 ∧
           q0 0 1 = qk 0 1 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧
           p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧
           p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 1 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ c 0 1 = a 0 0 ∧
           p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 0 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ c 0 1 = a 0 1 ∧
           p 1 = b 1 0 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 1 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ c 0 1 = (a 1 0)⁻¹ ∧
           p 0 = b 0 1 * qk 0 1 1 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 0 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ c 0 1 = (a 1 1)⁻¹ ∧
           p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           a 0 0 = a 0 1 ∧ c 0 1 = a 0 0))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
         (a 0 0 = (a 1 0)⁻¹ ∧ b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0 ∧
           (q0 0 1 = 0 ∨ c 0 1 = 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 0 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 0 0 = 0 ∧ b 1 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
         (a 1 1 = (a 0 1)⁻¹ ∧ b 0 1 = -(((a 1 1)⁻¹ : kˣ) : k) * b 1 1 ∧
           (q0 0 1 = 0 ∨ c 0 1 = 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           a 1 0 = a 1 1 ∧ c 0 1 = (a 1 1)⁻¹))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 0 0 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 1 0 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 1 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧
           b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1) ∧
           b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
         (q0 0 1 = 0 ∧ a 1 0 = (a 0 0)⁻¹ ∧
           b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1) ∧
           b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0) ∨
         (a 1 0 = (a 0 0)⁻¹ ∧ a 0 1 = (a 1 1)⁻¹ ∧
           b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0 ∧
           b 0 1 = -(((a 1 1)⁻¹ : kˣ) : k) * b 1 1 ∧
           (c 0 1 = 1 ∨ q0 0 1 = 0))))) := by
  rfl

theorem isTwoVar2Table4Valid_iff {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsTwoVar2Table4Valid a b p c q0 qk ↔
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((c 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         (c 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0) ∨
         (c 0 1 = 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0) ∨
         (p 0 = 0 ∧ p 1 = 0 ∧ (c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         ((c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧
           p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧ p 1 = 0) ∨
         ((c 0 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = b 1 1 ∧
           p 0 = 0 ∧ p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)) ∨
         ((c 0 1 : k) ≠ 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧ b 1 0 = b 1 1 ∧
           q0 0 1 = qk 0 1 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧
           p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1) ∧
           p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 1 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ c 0 1 = a 0 0 ∧
           p 1 = b 1 1 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 0 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ c 0 1 = a 0 1 ∧
           p 1 = b 1 0 * qk 0 1 0 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 1 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ c 0 1 = (a 1 0)⁻¹ ∧
           p 0 = b 0 1 * qk 0 1 1 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 0 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ c 0 1 = (a 1 1)⁻¹ ∧
           p 0 = b 0 0 * qk 0 1 1 / ((c 0 1 : k) - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           a 0 0 = a 0 1 ∧ c 0 1 = a 0 0))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
         (a 0 0 = (a 1 0)⁻¹ ∧ b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0 ∧
           (q0 0 1 = 0 ∨ c 0 1 = 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 0 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 0 0 = 0 ∧ b 1 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
         (a 1 1 = (a 0 1)⁻¹ ∧ b 0 1 = -(((a 1 1)⁻¹ : kˣ) : k) * b 1 1 ∧
           (q0 0 1 = 0 ∨ c 0 1 = 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           a 1 0 = a 1 1 ∧ c 0 1 = (a 1 1)⁻¹))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 0 0 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 1 0 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        b 1 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧
           b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1) ∧
           b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
         (q0 0 1 = 0 ∧ a 1 0 = (a 0 0)⁻¹ ∧
           b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1) ∧
           b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0) ∨
         (a 1 0 = (a 0 0)⁻¹ ∧ a 0 1 = (a 1 1)⁻¹ ∧
           b 1 0 = -(((a 0 0)⁻¹ : kˣ) : k) * b 0 0 ∧
           b 0 1 = -(((a 1 1)⁻¹ : kˣ) : k) * b 1 1 ∧
           (c 0 1 = 1 ∨ q0 0 1 = 0)))) := by
  exact Iff.rfl

/-- Exact reduction of `TwoVarNuTConds ∧ TwoVarNuXConds` at `n = 2` to the scalar system
`(4.6)–(4.11)`/`(firstsecondrel2)–(fourthsecondrel2)`. -/
theorem twoVar2_conds_iff {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    (TwoVarNuTConds a p q0 qk ∧ TwoVarNuXConds a b p c q0 qk) ↔
      (((a 0 0 : k) - 1) * p 0 = 0 ∧ ((a 0 1 : k) - 1) * p 0 = 0 ∧
       ((a 1 0 : k) - 1) * p 1 = 0 ∧ ((a 1 1 : k) - 1) * p 1 = 0 ∧
       ((a 0 0 : k) * (a 1 0 : k) - 1) * q0 0 1 = 0 ∧
       ((a 0 1 : k) * (a 1 1 : k) - 1) * q0 0 1 = 0 ∧
       ((a 1 0 : k) - 1) * qk 0 1 0 = 0 ∧ ((a 1 1 : k) - 1) * qk 0 1 0 = 0 ∧
       ((a 0 0 : k) - 1) * qk 0 1 1 = 0 ∧ ((a 0 1 : k) - 1) * qk 0 1 1 = 0 ∧
       b 0 0 * ((a 1 0 : k) - 1) = b 1 0 * ((a 0 0 : k) - 1) ∧
       b 0 1 * ((a 1 1 : k) - 1) = b 1 1 * ((a 0 1 : k) - 1) ∧
       p 1 * ((c 0 1 : k) * (((a 0 0)⁻¹ : kˣ) : k) - 1) = b 1 0 * qk 0 1 0 ∧
       p 1 * ((c 0 1 : k) * (((a 0 1)⁻¹ : kˣ) : k) - 1) = b 1 1 * qk 0 1 0 ∧
       p 0 * ((((c 0 1)⁻¹ : kˣ) : k) * (((a 1 0)⁻¹ : kˣ) : k) - 1) =
         -(((c 0 1)⁻¹ : kˣ) : k) * b 0 0 * qk 0 1 1 ∧
       p 0 * ((((c 0 1)⁻¹ : kˣ) : k) * (((a 1 1)⁻¹ : kˣ) : k) - 1) =
         -(((c 0 1)⁻¹ : kˣ) : k) * b 0 1 * qk 0 1 1 ∧
       ((c 0 1 : k) - 1) * q0 0 1 = qk 0 1 0 * qk 0 1 1) := by
  rw [twoVarNuTConds_iff, twoVarNuXConds_iff, skewPBWVarAutoConds_iff]
  have hlt2 : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hu01 : spbwVarU c 0 1 = c 0 1 := spbwVarU_of_lt (by decide)
  have hw01 : spbwVarW c qk 0 1 = qk 0 1 0 := spbwVarW_of_lt (by decide)
  have hu10 : spbwVarU c 1 0 = (c 0 1)⁻¹ := spbwVarU_of_gt (by decide)
  have hw10 : spbwVarW c qk 1 0 = -(((c 0 1)⁻¹ : kˣ) : k) * qk 0 1 1 := spbwVarW_of_gt (by decide)
  have hqk0_mul : ∀ (x y : k), (x * y - x) * qk 0 1 0 = x * ((y - 1) * qk 0 1 0) :=
    fun x y ↦ by ring
  have hqk1_mul : ∀ (x y : k), (x * y - y) * qk 0 1 1 = y * ((x - 1) * qk 0 1 1) :=
    fun x y ↦ by ring
  have hp_inv : ∀ (u : kˣ) (t : k), ((u : k) - 1) * t = 0 → t * (((u⁻¹ : kˣ) : k) - 1) = 0 :=
    fun u t h ↦ by
      have h1 : (u : k) * (t * (((u⁻¹ : kˣ) : k) - 1)) = -(((u : k) - 1) * t) := by
        calc (u : k) * (t * (((u⁻¹ : kˣ) : k) - 1))
            = t * ((u : k) * (((u⁻¹ : kˣ) : k)) - (u : k)) := by ring
          _ = t * (1 - (u : k)) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = -(((u : k) - 1) * t) := by ring
      rw [h, neg_zero] at h1
      exact mul_left_cancel₀ u.ne_zero (h1.trans (mul_zero _).symm)
  constructor
  · rintro ⟨⟨hp, hqq⟩, ⟨hbr, _, hpi, _, hvar⟩⟩
    have hp00 := hp 0 0; have hp01 := hp 1 0; have hp10 := hp 0 1; have hp11 := hp 1 1
    have hqq0 := hqq 0 0 1 (by decide)
    have hqq1 := hqq 1 0 1 (by decide)
    have hq10 := hqq0.2 0; have hq11 := hqq1.2 0; have hq20 := hqq0.2 1; have hq21 := hqq1.2 1
    rw [hqk0_mul] at hq10 hq11; rw [hqk1_mul] at hq20 hq21
    have hpi010 := hpi 0 0 1 (by decide); have hpi110 := hpi 1 0 1 (by decide)
    have hpi001 := hpi 0 1 0 (by decide); have hpi101 := hpi 1 1 0 (by decide)
    rw [hu01, hw01] at hpi010 hpi110
    rw [hu10, hw10] at hpi001 hpi101
    have hslice := (skewPBWVarAutoSlice_iff c q0 qk 0 0 1).mp (hvar 0 0 1 (by decide))
    have hvar0 : ((c 0 1 : k) - 1) * q0 0 1 = qk 0 1 0 * qk 0 1 1 := by
      have h5 := hslice.2.2.2.2
      simp only [spbwVarU_self, hu01, Units.val_one, mul_one, spbwVarW_self, hw01, mul_zero,
        zero_mul, Fin.sum_univ_two, add_zero] at h5
      linear_combination h5
    exact ⟨hp00, hp01, hp10, hp11, hqq0.1, hqq1.1,
      mul_left_cancel₀ (a 0 0).ne_zero (hq10.trans (mul_zero _).symm),
      mul_left_cancel₀ (a 0 1).ne_zero (hq11.trans (mul_zero _).symm),
      mul_left_cancel₀ (a 1 0).ne_zero (hq20.trans (mul_zero _).symm),
      mul_left_cancel₀ (a 1 1).ne_zero (hq21.trans (mul_zero _).symm),
      hbr 0 0 1 (by decide), hbr 1 0 1 (by decide),
      hpi010, hpi110, by linear_combination hpi001, by linear_combination hpi101, hvar0⟩
  · rintro ⟨hp00, hp01, hp10, hp11, hq00, hq01, hq10, hq11, hq20, hq21,
      hb0, hb1, hpi010, hpi110, hpi001, hpi101, hvar0⟩
    refine ⟨⟨fun l i ↦ by fin_cases l <;> fin_cases i <;> assumption,
        fun l i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          fin_cases l
          · refine ⟨hq00, fun r ↦ by
              fin_cases r
              · dsimp; rw [hqk0_mul, hq10, mul_zero]
              · dsimp; rw [hqk1_mul, hq20, mul_zero]⟩
          · refine ⟨hq01, fun r ↦ by
              fin_cases r
              · dsimp; rw [hqk0_mul, hq11, mul_zero]
              · dsimp; rw [hqk1_mul, hq21, mul_zero]⟩⟩,
      ⟨fun l s i hsi ↦ by
          fin_cases l <;> fin_cases s <;> fin_cases i <;>
            first | exact absurd rfl hsi | exact hb0 | exact hb0.symm | exact hb1 | exact hb1.symm,
       fun l s i hsi ↦ by
          fin_cases l <;> fin_cases s <;> fin_cases i <;>
            first | exact absurd rfl hsi |
              (dsimp; rw [hw01]; linear_combination hq10) |
              (dsimp; rw [hw01]; linear_combination hq11) |
              (dsimp; rw [hw10, mul_assoc, mul_comm (qk 0 1 1), hq20, mul_zero]) |
              (dsimp; rw [hw10, mul_assoc, mul_comm (qk 0 1 1), hq21, mul_zero]),
       fun l s i hsi ↦ by
          fin_cases l <;> fin_cases s <;> fin_cases i <;>
            first | exact absurd rfl hsi |
              (dsimp; rw [hu01, hw01]; exact hpi010) |
              (dsimp; rw [hu01, hw01]; exact hpi110) |
              (dsimp; rw [hu10, hw10]; linear_combination hpi001) |
              (dsimp; rw [hu10, hw10]; linear_combination hpi101),
       fun l s ↦ by
          fin_cases l <;> fin_cases s <;> dsimp
          · exact hp_inv (a 0 0) (p 0) hp00
          · exact hp_inv (a 1 0) (p 1) hp10
          · exact hp_inv (a 0 1) (p 0) hp01
          · exact hp_inv (a 1 1) (p 1) hp11,
       fun s i j hij ↦ by
          obtain ⟨rfl, rfl⟩ := hlt2 i j hij
          refine (skewPBWVarAutoSlice_iff c q0 qk s 0 1).mpr
            ⟨fun hs0 hs1 ↦ by fin_cases s <;> simp at hs0 hs1, ?_, ?_,
             fun r _ hr0 hr1 ↦ by fin_cases r <;> simp at hr0 hr1, ?_⟩
          · fin_cases s <;> dsimp
            · rw [hu01, hw01]; ring
            · rw [spbwVarU_self, spbwVarW_self, Units.val_one]; ring
          · fin_cases s <;> dsimp
            · rw [spbwVarU_self, spbwVarW_self, Units.val_one]; ring
            · rw [hu10, hw10, Units.val_inv_eq_inv_val]
              field_simp [(c 0 1).ne_zero]; ring
          · fin_cases s <;> dsimp
            · simp only [spbwVarU_self, hu01, Units.val_one, mul_one, spbwVarW_self, hw01,
                mul_zero, zero_mul, Fin.sum_univ_two, add_zero]
              linear_combination hvar0
            · simp only [spbwVarU_self, hu10, Units.val_one, one_mul, spbwVarW_self, hw10,
                mul_zero, Fin.sum_univ_two, Units.val_inv_eq_inv_val]
              field_simp [(c 0 1).ne_zero]
              linear_combination -hvar0⟩⟩

private lemma twoVar2_table4_to_conds {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k)
    (ht : IsTwoVar2Table4Valid a b p c q0 qk) :
    TwoVarNuTConds a p q0 qk ∧ TwoVarNuXConds a b p c q0 qk := by
  rw [twoVar2_conds_iff]
  rw [isTwoVar2Table4Valid_iff] at ht
  rcases ht with ⟨ha00, ha01, ha10, ha11, hA⟩ |
      ⟨ha00, ha01, ha10, ha11, hB⟩ | ⟨ha00, ha01, ha10, ha11, hC⟩ |
      ⟨ha00, ha01, ha10, ha11, hD⟩ | ⟨ha00, ha01, ha10, ha11, hE⟩ |
      ⟨ha00, ha01, ha10, ha11, hF⟩ | ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq1, hq2, hG⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2, hb10, hb01⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2, hb00, hb11⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq1, hq2, hJ⟩ |
      ⟨ha00, ha01, ha10, ha11, hK⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2, hb00, hb01⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2, hb01, hb10⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2, hb10, hb01⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2, hb11, hb10⟩ |
      ⟨ha00, ha01, ha10, ha11, hp0, hp1, hq1, hq2, hP⟩
  · have ha00u : a 0 0 = 1 := Units.ext ha00
    have ha01u : a 0 1 = 1 := Units.ext ha01
    have ha10u : a 1 0 = 1 := Units.ext ha10
    have ha11u : a 1 1 = 1 := Units.ext ha11
    rcases hA with ⟨hc1, hq1, hq2⟩ | ⟨hc1, hq1, _, hb00, hb01⟩ |
        ⟨hc1, _, hq2, hb10, hb11⟩ | ⟨hp0, hp1, _, hq0, hq1, hq2⟩ |
        ⟨hc1, hq0, hq1, _, hb0, hp0, hp1⟩ | ⟨hc1, hq0, _, hq2, hb1, hp0, hp1⟩ |
        ⟨hc1, _, _, hb0, hb1, hq0, hp0, hp1⟩
    · simp [ha00u, ha01u, ha10u, ha11u, hc1, hq1, hq2]
    · simp [ha00u, ha01u, ha10u, ha11u, hc1, hq1, hb00, hb01]
    · simp [ha00u, ha01u, ha10u, ha11u, hc1, hq2, hb10, hb11]
    · simp [ha00, ha01, ha10, ha11, hp0, hp1, hq0, hq1, hq2]
    · have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr hc1
      simp only [ha00u, ha01u, ha10u, ha11u, hp0, hp1, hq0, hq1, ← hb0, sub_self, zero_mul,
        mul_zero, inv_one, Units.val_one, mul_one, Units.val_inv_eq_inv_val, true_and, and_true]
      refine ⟨?_, ?_⟩ <;> · field_simp [(c 0 1).ne_zero, hc0]; ring
    · have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr hc1
      simp only [ha00u, ha01u, ha10u, ha11u, hp0, hp1, hq0, hq2, ← hb1, sub_self, zero_mul,
        mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      refine ⟨?_, ?_⟩ <;> field_simp [hc0]
    · have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr hc1
      simp only [ha00u, ha01u, ha10u, ha11u, hp0, hp1, hq0, ← hb0, ← hb1, sub_self, zero_mul,
        mul_zero, inv_one, Units.val_one, mul_one, Units.val_inv_eq_inv_val, true_and]
      refine ⟨by field_simp [hc0], by field_simp [hc0],
        by field_simp [(c 0 1).ne_zero, hc0]; ring,
        by field_simp [(c 0 1).ne_zero, hc0]; ring, by field_simp [hc0]⟩
  · have ha01u : a 0 1 = 1 := Units.ext ha01
    have ha10u : a 1 0 = 1 := Units.ext ha10
    have ha11u : a 1 1 = 1 := Units.ext ha11
    rcases hB with ⟨hp0, hp1, hb10, hq0, hq2, hbq⟩ |
        ⟨hp0, hb10, hq0, hq2, hc1, hp1⟩
    · simp only [ha01u, ha10u, ha11u, hp0, hp1, hb10, hq0, hq2,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      rcases hbq with hb11 | hq1
      · simp [hb11]
      · simp [hq1]
    · have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [hc1] using ha00)
      have hca : (c 0 1 : k) * (((a 0 0)⁻¹ : kˣ) : k) = 1 := by
        rw [hc1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp only [ha01u, ha10u, ha11u, hp0, hp1, hb10, hq0, hq2, hca,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      field_simp [hc0]
  · have ha00u : a 0 0 = 1 := Units.ext ha00
    have ha10u : a 1 0 = 1 := Units.ext ha10
    have ha11u : a 1 1 = 1 := Units.ext ha11
    rcases hC with ⟨hp0, hp1, hb11, hq0, hq2, hbq⟩ |
        ⟨hp0, hb11, hq0, hq2, hc1, hp1⟩
    · simp only [ha00u, ha10u, ha11u, hp0, hp1, hb11, hq0, hq2,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      rcases hbq with hb10 | hq1
      · simp [hb10]
      · simp [hq1]
    · have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr (by simpa [hc1] using ha01)
      have hca : (c 0 1 : k) * (((a 0 1)⁻¹ : kˣ) : k) = 1 := by
        rw [hc1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp only [ha00u, ha10u, ha11u, hp0, hp1, hb11, hq0, hq2, hca,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      field_simp [hc0]
  · have ha00u : a 0 0 = 1 := Units.ext ha00
    have ha01u : a 0 1 = 1 := Units.ext ha01
    have ha11u : a 1 1 = 1 := Units.ext ha11
    rcases hD with ⟨hp0, hp1, hb00, hq0, hq1, hbq⟩ |
        ⟨hp1, hb00, hq0, hq1, hc1, hp0⟩
    · simp only [ha00u, ha01u, ha11u, hp0, hp1, hb00, hq0, hq1,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      rcases hbq with hb01 | hq2
      · simp [hb01]
      · simp [hq2]
    · have hcne : (c 0 1 : k) ≠ 1 := by
        intro h1
        apply ha10
        have h1u : (a 1 0)⁻¹ = 1 := hc1.symm.trans (Units.ext h1)
        exact congrArg Units.val (inv_eq_one.mp h1u)
      have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr hcne
      have hca : (((c 0 1)⁻¹ : kˣ) : k) * (((a 1 0)⁻¹ : kˣ) : k) = 1 := by
        rw [hc1, inv_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hca' : ((c 0 1 : k)⁻¹ * (a 1 0 : k)⁻¹) = 1 := by
        simpa [Units.val_inv_eq_inv_val] using hca
      simp only [ha00u, ha01u, ha11u, hp0, hp1, hb00, hq0, hq1,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one,
        Units.val_inv_eq_inv_val, hca', true_and, and_true]
      field_simp [(c 0 1).ne_zero, hc0]; ring
  · have ha00u : a 0 0 = 1 := Units.ext ha00
    have ha01u : a 0 1 = 1 := Units.ext ha01
    have ha10u : a 1 0 = 1 := Units.ext ha10
    rcases hE with ⟨hp0, hp1, hb01, hq0, hq1, hbq⟩ |
        ⟨hp1, hb01, hq0, hq1, hc1, hp0⟩
    · simp only [ha00u, ha01u, ha10u, hp0, hp1, hb01, hq0, hq1,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one, true_and, and_true]
      rcases hbq with hb00 | hq2
      · simp [hb00]
      · simp [hq2]
    · have hcne : (c 0 1 : k) ≠ 1 := by
        intro h1
        apply ha11
        have h1u : (a 1 1)⁻¹ = 1 := hc1.symm.trans (Units.ext h1)
        exact congrArg Units.val (inv_eq_one.mp h1u)
      have hc0 : (c 0 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr hcne
      have hca : (((c 0 1)⁻¹ : kˣ) : k) * (((a 1 1)⁻¹ : kˣ) : k) = 1 := by
        rw [hc1, inv_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hca' : ((c 0 1 : k)⁻¹ * (a 1 1 : k)⁻¹) = 1 := by
        simpa [Units.val_inv_eq_inv_val] using hca
      simp only [ha00u, ha01u, ha10u, hp0, hp1, hb01, hq0, hq1,
        sub_self, zero_mul, mul_zero, inv_one, Units.val_one, mul_one,
        Units.val_inv_eq_inv_val, hca', true_and, and_true]
      field_simp [(c 0 1).ne_zero, hc0]; ring
  · have ha10u : a 1 0 = 1 := Units.ext ha10
    have ha11u : a 1 1 = 1 := Units.ext ha11
    rcases hF with ⟨hp0, hp1, hb10, hb11, hq0, hq2⟩ |
        ⟨hp0, hb10, hb11, hq0, hq2, ha0eq, hc1⟩
    · simp [ha10u, ha11u, hp0, hp1, hb10, hb11, hq0, hq2]
    · simp [ha10u, ha11u, hp0, hb10, hb11, hq0, hq2, ha0eq, hc1]
  · rcases hG with ⟨hq0, hb⟩ | ⟨ha_inv, hb, hq0c⟩
    · have ha0 : (a 0 0 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha00
      simp only [ha01, ha11, hp0, hp1, hq0, hq1, hq2, hb, sub_self, mul_zero, zero_mul,
        true_and, and_true]
      field_simp [ha0]
    · have ha_inv' : a 1 0 = (a 0 0)⁻¹ := by rw [ha_inv, inv_inv]
      rcases hq0c with hq0 | hc1
      · simp only [ha01, ha11, hp0, hp1, hq0, hq1, hq2, hb, ha_inv', sub_self, mul_zero,
          zero_mul, Units.val_inv_eq_inv_val, true_and, and_true]
        field_simp [(a 0 0).ne_zero]; ring
      · simp only [ha01, ha11, hp0, hp1, hq1, hq2, hb, ha_inv', hc1, sub_self, mul_zero,
          zero_mul, one_mul, Units.val_one, Units.val_inv_eq_inv_val, true_and, and_true]
        refine ⟨?_, ?_⟩ <;> · field_simp [(a 0 0).ne_zero]; ring
  · simp [ha01, ha10, hp0, hp1, hq0, hq1, hq2, hb10, hb01]
  · simp [ha00, ha11, hp0, hp1, hq0, hq1, hq2, hb00, hb11]
  · rcases hJ with ⟨hq0, hb⟩ | ⟨ha_inv, hb, hq0c⟩
    · have ha1 : (a 1 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha11
      simp only [ha00, ha10, hp0, hp1, hq0, hq1, hq2, hb, sub_self, mul_zero, zero_mul,
        true_and, and_true]
      field_simp [ha1]
    · have ha_inv' : a 0 1 = (a 1 1)⁻¹ := by rw [ha_inv, inv_inv]
      rcases hq0c with hq0 | hc1
      · simp only [ha00, ha10, hp0, hp1, hq0, hq1, hq2, hb, ha_inv', sub_self, mul_zero,
          zero_mul, Units.val_inv_eq_inv_val, true_and, and_true]
        field_simp [(a 1 1).ne_zero]; ring
      · simp only [ha00, ha10, hp0, hp1, hq1, hq2, hb, ha_inv', hc1, sub_self, mul_zero,
          zero_mul, one_mul, Units.val_one, Units.val_inv_eq_inv_val, true_and, and_true]
        refine ⟨?_, ?_⟩ <;> · field_simp [(a 1 1).ne_zero]; ring
  · have ha00u : a 0 0 = 1 := Units.ext ha00
    have ha01u : a 0 1 = 1 := Units.ext ha01
    rcases hK with ⟨hp0, hp1, hb00, hb01, hq0, hq1⟩ |
        ⟨hp1, hb00, hb01, hq0, hq1, ha1eq, hc1⟩
    · simp [ha00u, ha01u, hp0, hp1, hb00, hb01, hq0, hq1]
    · simp [ha00u, ha01u, hp1, hb00, hb01, hq0, hq1, ha1eq, hc1]
  · have ha1 : (a 1 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha11
    simp only [ha00, hp0, hp1, hq0, hq1, hq2, hb00, hb01, sub_self, mul_zero, zero_mul,
      true_and, and_true]
    field_simp [ha1]
  · have ha0 : (a 0 0 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha00
    simp only [ha01, hp0, hp1, hq0, hq1, hq2, hb01, hb10, sub_self, mul_zero, zero_mul,
      true_and, and_true]
    field_simp [ha0]
  · have ha1 : (a 1 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha11
    simp only [ha10, hp0, hp1, hq0, hq1, hq2, hb10, hb01, sub_self, mul_zero, zero_mul,
      true_and, and_true]
    field_simp [ha1]
  · have ha0 : (a 0 0 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha00
    simp only [ha11, hp0, hp1, hq0, hq1, hq2, hb11, hb10, sub_self, mul_zero, zero_mul,
      true_and, and_true]
    field_simp [ha0]
  · rcases hP with ⟨hq0, hb01, hb10⟩ | ⟨hq0, ha_inv, hb01, hb10⟩ |
        ⟨ha10_inv, ha01_inv, hb10, hb01, hcq0⟩
    · have ha0 : (a 0 0 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha00
      have ha1 : (a 1 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha11
      simp only [hp0, hp1, hq0, hq1, hq2, hb01, hb10, zero_mul, mul_zero, true_and, and_true]
      refine ⟨?_, ?_⟩
      · field_simp [ha0]
      · field_simp [ha1]
    · have ha1 : (a 1 1 : k) - 1 ≠ 0 := sub_ne_zero.mpr ha11
      simp only [hp0, hp1, hq0, hq1, hq2, hb01, hb10, ha_inv, zero_mul, mul_zero,
        Units.val_inv_eq_inv_val, true_and, and_true]
      refine ⟨?_, ?_⟩
      · field_simp [(a 0 0).ne_zero]; ring
      · field_simp [ha1]
    · simp only [hp0, hp1, hq1, hq2, hb10, hb01, ha10_inv, ha01_inv, zero_mul, mul_zero,
        Units.val_inv_eq_inv_val, true_and]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · field_simp [(a 0 0).ne_zero]; ring
      · field_simp [(a 1 1).ne_zero]; ring
      · field_simp [(a 0 0).ne_zero]; ring
      · field_simp [(a 1 1).ne_zero]; ring
      · rcases hcq0 with hc1 | hq0
        · simp [hc1]
        · simp [hq0]

/-- Proposition 4.1: in Table 4 cases `(a)–(p)` (with the five printed
typos in `(d₂)`, `(e₂)`, `(g₂)`, `(j₂)`, `(k₂)` repaired), `ν_{t₁}, ν_{t₂}, ν_{x₁}, ν_{x₂}`
simultaneously extend to commuting algebra automorphisms. -/
theorem twoVar2_table4_auto_and_comm {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → Fin 2 → kˣ}
    {b : Fin 2 → Fin 2 → k} {p : Fin 2 → k} {c : Fin 2 → Fin 2 → kˣ}
    {q0 : Fin 2 → Fin 2 → k} {qk : Fin 2 → Fin 2 → Fin 2 → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ht : IsTwoVar2Table4Valid a b p c q0 qk) :
    ∃ (νt : Fin 2 → (A ≃ₐ[k] A)) (νx : Fin 2 → (A ≃ₐ[k] A)),
      (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) k), νt l (ι f) = ι f) ∧
      (∀ (l : Fin 2) (i : Fin 2), νt l (x i) = (a i l : k) • x i) ∧
      (∀ (s : Fin 2) (f : MvPolynomial (Fin 2) k),
        νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
      (∀ s : Fin 2, νx s (x s) = x s) ∧
      (∀ s j : Fin 2, s < j → νx s (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ s i : Fin 2, i < s →
        νx s (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s)) ∧
      (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
      (∀ (l : Fin 2) (s : Fin 2) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
      (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y)) :=
  let ⟨hT, hX⟩ := twoVar2_table4_to_conds a b p c q0 qk ht
  twoVar_auto_of_conds hs hT hX

/-- Theorem 4.2: any 2-generator two-variable skew PBW extension over a
characteristic-zero field satisfying one of the Table 4 cases `(a)–(p)` (with the five repaired
entries) is differentially smooth. -/
theorem twoVar2_table4_isDifferentiallySmooth {k A : Type*} [Field k] [CharZero k]
    [Ring A] [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → Fin 2 → kˣ}
    {b : Fin 2 → Fin 2 → k} {p : Fin 2 → k} {c : Fin 2 → Fin 2 → kˣ}
    {q0 : Fin 2 → Fin 2 → k} {qk : Fin 2 → Fin 2 → Fin 2 → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (ht : IsTwoVar2Table4Valid a b p c q0 qk) :
    IsDifferentiallySmooth k A :=
  let ⟨hT, hX⟩ := twoVar2_table4_to_conds a b p c q0 qk ht
  twoVar_isDifferentiallySmooth_of_conds hs hT hX (fun _ _ _ _ _ _ ↦ by omega)

end Prop41Thm42

end Papers.arxiv_2409_18947
