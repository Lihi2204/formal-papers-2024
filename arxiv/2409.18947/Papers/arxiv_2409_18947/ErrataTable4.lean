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

public import Papers.arxiv_2409_18947.TwoVar2
public import Papers.arxiv_2409_18947.TwoVarHighDim
public import TauCeti.Algebra.OreExtension.Triangular

/-!
# Formalization Notes Counterexamples: Table 4 Two-Variable Typos (Section 4.1)

Formalizes verbatim printed Table 4 (`L1630–1674`) in Proposition 4.1
of `arXiv:2409.18947v1` together with compiling proofs and counterexamples for all five Table 4
typos (`L1645, L1648, L1654, L1661, L1664`, and `L1764` in the proof):

- `IsTwoVar2Table4Printed`: verbatim printed Table 4 (`c_{1,2} = a_{211}` in `(d₂)` and `(e₂)`,
  `b_{21} = -a_{211}⁻¹ b_{11}` and `c_{1,2} = 0` in `(g₂)`, `b_{12} = -a_{122}⁻¹ b_{22}` and
  `c_{1,2} = 0` in `(j₂)`, and `c_{1,2} = a_{222}` in `(k₂)`).
- `twoVar_assoc_forces_p0_eq_zero_of_b0_zero`, `twoVar2_printed_d2_no_nuX`,
  `twoVar2_printed_e2_no_nuX`, and `twoVar2_printed_k2_no_nuX`: associativity and `TwoVarNuXConds`
  obstructions to the printed `(d₂)`, `(e₂)`, and `(k₂)` entries.
- `twoVar2_k2_repaired_witness`, `twoVar2_g2_repaired_witness`, and `twoVar2_j2_repaired_witness`:
  explicit two-step injective Ore extensions over `ℚ[t₁, t₂]` realizing repaired `(k₂)`, `(g₂)`,
  and `(j₂)`, each satisfying `IsTwoVarSkewPBW`, `IsTwoVar2Table4Valid`, commuting automorphisms,
  and differential smoothness while refuting `IsTwoVar2Table4Printed`.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus MvPolynomial SkewPBW TauCeti

section Erratum4_Table4

/-- Verbatim printed Table 4 (`L1630–1674`) in Proposition 4.1,
including the printed typos in `(d₂)`, `(e₂)`, `(g₂)`, `(j₂)`, and `(k₂)`. -/
def IsTwoVar2Table4Printed {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (cVal : Fin 2 → Fin 2 → k)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) : Prop :=
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((cVal 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
     (cVal 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0) ∨
     (cVal 0 1 = 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0) ∨
     (p 0 = 0 ∧ p 1 = 0 ∧ cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
     (cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧
       p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧ p 1 = 0) ∨
     (cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = b 1 1 ∧
       p 0 = 0 ∧ p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)) ∨
     (cVal 0 1 ≠ 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧ b 1 0 = b 1 1 ∧
       q0 0 1 = qk 0 1 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧
       p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧
       p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
       (b 1 1 = 0 ∨ qk 0 1 0 = 0)) ∨
     (p 0 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ cVal 0 1 = (a 0 0 : k) ∧
       p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
       (b 1 0 = 0 ∨ qk 0 1 0 = 0)) ∨
     (p 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ cVal 0 1 = (a 0 1 : k) ∧
       p 1 = b 1 0 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
       (b 0 1 = 0 ∨ qk 0 1 1 = 0)) ∨
     (p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ cVal 0 1 = (a 1 0 : k) ∧
       p 0 = b 0 1 * qk 0 1 1 / (cVal 0 1 - 1)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
       (b 0 0 = 0 ∨ qk 0 1 1 = 0)) ∨
     (p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ cVal 0 1 = (a 1 0 : k) ∧
       p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0) ∨
     (p 0 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
       a 0 0 = a 0 1 ∧ cVal 0 1 = (a 0 0 : k)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    ((q0 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
     (a 0 0 = (a 1 0)⁻¹ ∧ b 1 0 = -(((a 1 0)⁻¹ : kˣ) : k) * b 0 0 ∧
       (q0 0 1 = 0 ∨ cVal 0 1 = 0)))) ∨
  ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 0 1 = 0) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 0 0 = 0 ∧ b 1 1 = 0) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
    p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
    ((q0 0 1 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
     (a 1 1 = (a 0 1)⁻¹ ∧ b 0 1 = -(((a 0 1)⁻¹ : kˣ) : k) * b 1 1 ∧
       (q0 0 1 = 0 ∨ cVal 0 1 = 0)))) ∨
  ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
    ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0) ∨
     (p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
       a 1 0 = a 1 1 ∧ cVal 0 1 = (a 1 1 : k)))) ∨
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
       (cVal 0 1 = 1 ∨ q0 0 1 = 0))))

theorem isTwoVar2Table4Printed_def {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (cVal : Fin 2 → Fin 2 → k)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsTwoVar2Table4Printed a b p cVal q0 qk =
      (((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((cVal 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         (cVal 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0) ∨
         (cVal 0 1 = 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0) ∨
         (p 0 = 0 ∧ p 1 = 0 ∧ cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         (cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧
           p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧ p 1 = 0) ∨
         (cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = b 1 1 ∧
           p 0 = 0 ∧ p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)) ∨
         (cVal 0 1 ≠ 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧ b 1 0 = b 1 1 ∧
           q0 0 1 = qk 0 1 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧
           p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧
           p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 1 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ cVal 0 1 = (a 0 0 : k) ∧
           p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 0 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ cVal 0 1 = (a 0 1 : k) ∧
           p 1 = b 1 0 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 1 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ cVal 0 1 = (a 1 0 : k) ∧
           p 0 = b 0 1 * qk 0 1 1 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 0 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ cVal 0 1 = (a 1 0 : k) ∧
           p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           a 0 0 = a 0 1 ∧ cVal 0 1 = (a 0 0 : k)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
         (a 0 0 = (a 1 0)⁻¹ ∧ b 1 0 = -(((a 1 0)⁻¹ : kˣ) : k) * b 0 0 ∧
           (q0 0 1 = 0 ∨ cVal 0 1 = 0)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 0 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 0 0 = 0 ∧ b 1 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
         (a 1 1 = (a 0 1)⁻¹ ∧ b 0 1 = -(((a 0 1)⁻¹ : kˣ) : k) * b 1 1 ∧
           (q0 0 1 = 0 ∨ cVal 0 1 = 0)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           a 1 0 = a 1 1 ∧ cVal 0 1 = (a 1 1 : k)))) ∨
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
           (cVal 0 1 = 1 ∨ q0 0 1 = 0))))) := by
  rfl

theorem isTwoVar2Table4Printed_iff {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (cVal : Fin 2 → Fin 2 → k)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsTwoVar2Table4Printed a b p cVal q0 qk ↔
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((cVal 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         (cVal 0 1 = 1 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0) ∨
         (cVal 0 1 = 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0) ∨
         (p 0 = 0 ∧ p 1 = 0 ∧ cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0) ∨
         (cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧
           p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧ p 1 = 0) ∨
         (cVal 0 1 ≠ 1 ∧ q0 0 1 = 0 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = b 1 1 ∧
           p 0 = 0 ∧ p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)) ∨
         (cVal 0 1 ≠ 1 ∧ qk 0 1 0 ≠ 0 ∧ qk 0 1 1 ≠ 0 ∧ b 0 0 = b 0 1 ∧ b 1 0 = b 1 1 ∧
           q0 0 1 = qk 0 1 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧
           p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1) ∧
           p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 1 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ cVal 0 1 = (a 0 0 : k) ∧
           p 1 = b 1 1 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           (b 1 0 = 0 ∨ qk 0 1 0 = 0)) ∨
         (p 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧ cVal 0 1 = (a 0 1 : k) ∧
           p 1 = b 1 0 * qk 0 1 0 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 1 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ cVal 0 1 = (a 1 0 : k) ∧
           p 0 = b 0 1 * qk 0 1 1 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           (b 0 0 = 0 ∨ qk 0 1 1 = 0)) ∨
         (p 1 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ cVal 0 1 = (a 1 0 : k) ∧
           p 0 = b 0 0 * qk 0 1 1 / (cVal 0 1 - 1)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) = 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0) ∨
         (p 0 = 0 ∧ b 1 0 = 0 ∧ b 1 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 1 = 0 ∧
           a 0 0 = a 0 1 ∧ cVal 0 1 = (a 0 0 : k)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 1 0 = b 0 0 * ((a 1 0 : k) - 1) / ((a 0 0 : k) - 1)) ∨
         (a 0 0 = (a 1 0)⁻¹ ∧ b 1 0 = -(((a 1 0)⁻¹ : kˣ) : k) * b 0 0 ∧
           (q0 0 1 = 0 ∨ cVal 0 1 = 0)))) ∨
      ((a 0 0 : k) ≠ 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 1 0 = 0 ∧ b 0 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) = 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧ b 0 0 = 0 ∧ b 1 1 = 0) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) ≠ 1 ∧ (a 1 0 : k) = 1 ∧ (a 1 1 : k) ≠ 1 ∧
        p 0 = 0 ∧ p 1 = 0 ∧ qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
        ((q0 0 1 = 0 ∧ b 0 1 = b 1 1 * ((a 0 1 : k) - 1) / ((a 1 1 : k) - 1)) ∨
         (a 1 1 = (a 0 1)⁻¹ ∧ b 0 1 = -(((a 0 1)⁻¹ : kˣ) : k) * b 1 1 ∧
           (q0 0 1 = 0 ∨ cVal 0 1 = 0)))) ∨
      ((a 0 0 : k) = 1 ∧ (a 0 1 : k) = 1 ∧ (a 1 0 : k) ≠ 1 ∧ (a 1 1 : k) ≠ 1 ∧
        ((p 0 = 0 ∧ p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0) ∨
         (p 1 = 0 ∧ b 0 0 = 0 ∧ b 0 1 = 0 ∧ q0 0 1 = 0 ∧ qk 0 1 0 = 0 ∧
           a 1 0 = a 1 1 ∧ cVal 0 1 = (a 1 1 : k)))) ∨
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
           (cVal 0 1 = 1 ∨ q0 0 1 = 0)))) := by
  exact Iff.rfl

/-- Associativity `x₁(t₁ t₂) = x₁(t₂ t₁)` together with `TwoVarNuXConds` in Table 4 `(d₂)` or
`(e₂)` (`b_{1l} = 0`, `a_{2l'} = 1`, `c_{1,2} ≠ 1`) forces `p₁ = 0`. -/
theorem twoVar_assoc_forces_p0_eq_zero_of_b0_zero {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → Fin 2 → kˣ}
    {b : Fin 2 → Fin 2 → k} {p : Fin 2 → k} {c : Fin 2 → Fin 2 → kˣ}
    {q0 : Fin 2 → Fin 2 → k} {qk : Fin 2 → Fin 2 → Fin 2 → k}
    (hs : IsTwoVarSkewPBW h a b p c q0 qk) (l : Fin 2) (hb0 : b 0 l = 0)
    (hal : (a 1 (if l = 0 then 1 else 0) : k) = 1) (hc1 : (c 0 1 : k) ≠ 1)
    (hX : TwoVarNuXConds a b p c q0 qk) : p 0 = 0 := by
  let l' : Fin 2 := if l = 0 then 1 else 0
  have hpb := twoVar_p_b_eq_of_isTwoVarSkewPBW hs 0
  have hpbl' : p 0 * b 0 l' = 0 := by
    by_cases hl0 : l = 0
    · subst hl0
      have hl' : l' = 1 := rfl
      rw [hl']
      rw [hb0, zero_sub, mul_neg, neg_eq_zero] at hpb
      exact hpb
    · have hl1 : l = 1 := by omega
      subst hl1
      have hl' : l' = 0 := rfl
      rw [hl']
      rw [hb0, sub_zero] at hpb
      exact hpb
  have hcond := (twoVarNuXConds_iff a b p c q0 qk).mp hX |>.2.2.1 l' 1 0 (by decide)
  rw [spbwVarU_of_gt (by decide : (0 : Fin 2) < 1)] at hcond
  have halu : a 1 l' = 1 := Units.ext hal
  rw [halu, inv_one, Units.val_one, mul_one, Units.val_inv_eq_inv_val] at hcond
  have hmul : p 0 * (p 0 * ((c 0 1 : k)⁻¹ - 1)) = 0 := by
    rw [hcond, ← mul_assoc, hpbl', zero_mul]
  have hcinv : (c 0 1 : k)⁻¹ - 1 ≠ 0 := fun h0 ↦
    hc1 (inv_injective ((sub_eq_zero.mp h0).trans inv_one.symm))
  rw [← mul_assoc] at hmul
  rcases mul_eq_zero.mp hmul with hpp | hne
  · exact mul_self_eq_zero.mp hpp
  · exact absurd hne hcinv

/-- Disproof of printed Table 4 `(d₂)` (`L1645`): when `c_{1,2} = a_{211}` (`a_{211}^2 ≠ 1`),
`b_{11} = 0`, and `p₁ ≠ 0`, `TwoVarNuXConds` cannot hold. -/
theorem twoVar2_printed_d2_no_nuX {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k)
    (hb00 : b 0 0 = 0) (ha10_sq : (a 1 0 : k) ^ 2 ≠ 1) (hc_d2 : c 0 1 = a 1 0)
    (hp0 : p 0 ≠ 0) : ¬ TwoVarNuXConds a b p c q0 qk := by
  intro hX
  have hcond := (twoVarNuXConds_iff a b p c q0 qk).mp hX |>.2.2.1 0 1 0 (by decide)
  rw [spbwVarU_of_gt (by decide : (0 : Fin 2) < 1), hc_d2, hb00, zero_mul,
    Units.val_inv_eq_inv_val] at hcond
  rcases mul_eq_zero.mp hcond with h0 | hinv
  · exact hp0 h0
  · have hsq1 : (a 1 0 : k) ^ 2 = 1 := by
      have ha : (a 1 0 : k) ≠ 0 := (a 1 0).ne_zero
      field_simp [ha] at hinv
      linear_combination -hinv
    exact ha10_sq hsq1

/-- Disproof of printed Table 4 `(e₂)` (`L1648`, `L1764`): when `c_{1,2} = a_{211} = 1`,
`a_{222} ≠ 1`, `b_{12} = 0`, and `p₁ ≠ 0`, `TwoVarNuXConds` cannot hold (and printed `c_{1,2} = 1`
causes division by zero in `p₁ = b_{11} q_{1,2}^{(2)} / (c_{1,2} - 1)`). -/
theorem twoVar2_printed_e2_no_nuX {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k)
    (hb01 : b 0 1 = 0) (ha11 : (a 1 1 : k) ≠ 1) (hc_e2 : (c 0 1 : k) = 1) (hp0 : p 0 ≠ 0) :
    ¬ TwoVarNuXConds a b p c q0 qk := by
  intro hX
  have hcond := (twoVarNuXConds_iff a b p c q0 qk).mp hX |>.2.2.1 1 1 0 (by decide)
  have hc01 : c 0 1 = 1 := Units.ext hc_e2
  rw [spbwVarU_of_gt (by decide : (0 : Fin 2) < 1), hb01, zero_mul, hc01,
    inv_one, Units.val_one, one_mul, Units.val_inv_eq_inv_val] at hcond
  rcases mul_eq_zero.mp hcond with h0 | hinv
  · exact hp0 h0
  · exact ha11 (inv_injective ((sub_eq_zero.mp hinv).trans inv_one.symm))

/-- Disproof of printed Table 4 `(k₂)` (`L1664`): when `c_{1,2} = a_{222}` (`a_{222}^2 ≠ 1`),
`b_{12} = 0`, and `p₁ ≠ 0`, `TwoVarNuXConds` cannot hold. -/
theorem twoVar2_printed_k2_no_nuX {k : Type*} [Field k] (a : Fin 2 → Fin 2 → kˣ)
    (b : Fin 2 → Fin 2 → k) (p : Fin 2 → k) (c : Fin 2 → Fin 2 → kˣ)
    (q0 : Fin 2 → Fin 2 → k) (qk : Fin 2 → Fin 2 → Fin 2 → k)
    (hb01 : b 0 1 = 0) (ha11_sq : (a 1 1 : k) ^ 2 ≠ 1) (hc_k2 : c 0 1 = a 1 1)
    (hp0 : p 0 ≠ 0) : ¬ TwoVarNuXConds a b p c q0 qk := by
  intro hX
  have hcond := (twoVarNuXConds_iff a b p c q0 qk).mp hX |>.2.2.1 1 1 0 (by decide)
  rw [spbwVarU_of_gt (by decide : (0 : Fin 2) < 1), hc_k2, hb01, zero_mul,
    Units.val_inv_eq_inv_val] at hcond
  rcases mul_eq_zero.mp hcond with h0 | hinv
  · exact hp0 h0
  · have hsq1 : (a 1 1 : k) ^ 2 = 1 := by
      have ha : (a 1 1 : k) ≠ 0 := (a 1 1).ne_zero
      field_simp [ha] at hinv
      linear_combination -hinv
    exact ha11_sq hsq1

/-- Total derivative `∂_{t₁} + ∂_{t₂}` on `MvPolynomial (Fin 2) ℚ` used for the `(k₂)` witness. -/
noncomputable def k2BaseDeriv :
    SigmaDerivation (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) where
  toLinearMap := (MvPolynomial.pderiv (0 : Fin 2)).toLinearMap +
    (MvPolynomial.pderiv (1 : Fin 2)).toLinearMap
  map_one' := by simp
  leibniz' a b := by
    simp only [LinearMap.add_apply, Derivation.coeFn_coe, AlgHom.id_apply, Derivation.leibniz,
      smul_eq_mul]
    ring

private lemma k2BaseDeriv_apply (f : MvPolynomial (Fin 2) ℚ) :
    k2BaseDeriv f = MvPolynomial.pderiv 0 f + MvPolynomial.pderiv 1 f := rfl

private lemma k2BaseDeriv_diagScale (u : ℚ) (f : MvPolynomial (Fin 2) ℚ) :
    k2BaseDeriv (mv2DiagAffineEndo u 0 u 0 f) =
      u • mv2DiagAffineEndo u 0 u 0 (k2BaseDeriv f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    simp [k2BaseDeriv_apply]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | mul_X a i ha =>
    have hX : mv2DiagAffineEndo u 0 u 0 (MvPolynomial.X i) =
        MvPolynomial.C u * MvPolynomial.X i := by
      fin_cases i
      · simp [mv2DiagAffineEndo_X_zero]
      · simp [mv2DiagAffineEndo_X_one]
    have hpi : k2BaseDeriv (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) = 1 := by
      fin_cases i
      · simp [k2BaseDeriv_apply, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      · simp [k2BaseDeriv_apply, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hpi_u : k2BaseDeriv (MvPolynomial.C u * MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.C u := by
      fin_cases i
      · simp [k2BaseDeriv_apply, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      · simp [k2BaseDeriv_apply, Derivation.leibniz,
          MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    calc k2BaseDeriv (mv2DiagAffineEndo u 0 u 0 (a * MvPolynomial.X i))
        = k2BaseDeriv (mv2DiagAffineEndo u 0 u 0 a * (MvPolynomial.C u * MvPolynomial.X i)) := by
            rw [map_mul, hX]
      _ = AlgHom.id ℚ _ (mv2DiagAffineEndo u 0 u 0 a) *
            k2BaseDeriv (MvPolynomial.C u * MvPolynomial.X i) +
          k2BaseDeriv (mv2DiagAffineEndo u 0 u 0 a) * (MvPolynomial.C u * MvPolynomial.X i) :=
          k2BaseDeriv.leibniz _ _
      _ = mv2DiagAffineEndo u 0 u 0 a * MvPolynomial.C u +
          (u • mv2DiagAffineEndo u 0 u 0 (k2BaseDeriv a)) *
            (MvPolynomial.C u * MvPolynomial.X i) := by
          rw [AlgHom.id_apply, hpi_u, ha]
      _ = u • mv2DiagAffineEndo u 0 u 0
            (AlgHom.id ℚ _ a * k2BaseDeriv (MvPolynomial.X i) +
              k2BaseDeriv a * MvPolynomial.X i) := by
          rw [AlgHom.id_apply, hpi, mul_one, map_add, map_mul, hX, smul_add]
          simp_rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
          ring
      _ = u • mv2DiagAffineEndo u 0 u 0 (k2BaseDeriv (a * MvPolynomial.X i)) := by
          rw [← k2BaseDeriv.leibniz]

/-- Scaling automorphism on the first Ore step for the repaired `(k₂)` witness (`x₂ x₁ = 2⁻¹ x₁ x₂`,
`x₂ t_l = 2 t_l x₂`). -/
noncomputable def k2ScaleAlgHom :
    OreExtension (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) k2BaseDeriv →ₐ[ℚ]
    OreExtension (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) k2BaseDeriv :=
  OreExtension.liftAlgHom
    (OreExtension.CAlgHom.comp (mv2DiagAffineEndo (2 : ℚ) 0 2 0))
    ((2⁻¹ : ℚ) • OreExtension.X) fun f ↦ by
      simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C, AlgHom.id_apply]
      rw [smul_mul_assoc, OreExtension.X_mul_C, AlgHom.id_apply, smul_add,
        ← OreExtension.CAlgHom_eq_C, ← map_smul, OreExtension.CAlgHom_eq_C,
        k2BaseDeriv_diagScale, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
        mul_smul_comm]

private noncomputable def k2ScaleInvAlgHom :
    OreExtension (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) k2BaseDeriv →ₐ[ℚ]
    OreExtension (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) k2BaseDeriv :=
  OreExtension.liftAlgHom
    (OreExtension.CAlgHom.comp (mv2DiagAffineEndo (2⁻¹ : ℚ) 0 (2⁻¹) 0))
    ((2 : ℚ) • OreExtension.X) fun f ↦ by
      simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C, AlgHom.id_apply]
      rw [smul_mul_assoc, OreExtension.X_mul_C, AlgHom.id_apply, smul_add,
        ← OreExtension.CAlgHom_eq_C, ← map_smul, OreExtension.CAlgHom_eq_C,
        k2BaseDeriv_diagScale, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul,
        mul_smul_comm]

private lemma k2ScaleAlgHom_injective : Function.Injective k2ScaleAlgHom := by
  have hcomp : k2ScaleInvAlgHom.comp k2ScaleAlgHom = AlgHom.id ℚ _ := by
    apply OreExtension.algHom_ext
    · intro f
      simp only [AlgHom.comp_apply, k2ScaleAlgHom, OreExtension.liftAlgHom_C,
        OreExtension.CAlgHom_eq_C, k2ScaleInvAlgHom]
      rw [← AlgHom.comp_apply (mv2DiagAffineEndo (2⁻¹ : ℚ) 0 (2⁻¹) 0), mv2DiagAffineEndo_comp,
        show (2 : ℚ) * 2⁻¹ = 1 by norm_num, show (2 : ℚ) * 0 + 0 = 0 by norm_num,
        mv2DiagAffineEndo_one_zero, AlgHom.id_apply, AlgHom.id_apply]
    · simp only [AlgHom.comp_apply, k2ScaleAlgHom, OreExtension.liftAlgHom_X, map_smul,
        k2ScaleInvAlgHom, smul_smul, AlgHom.id_apply]
      norm_num
  exact Function.LeftInverse.injective (AlgHom.congr_fun hcomp)

/-- Repaired Table 4 `(k₂)` witness (`L1664`): explicit two-step Ore extension over `ℚ[t₁, t₂]`
with `x₁ t_l = t_l x₁ + 1`, `x₂ t_l = 2 t_l x₂`, and `x₂ x₁ = 2⁻¹ x₁ x₂` (`c_{1,2} = a_{222}⁻¹`),
satisfying `IsTwoVarSkewPBW`, `IsTwoVar2Table4Valid`, commuting automorphisms, and differential
smoothness while refuting `IsTwoVar2Table4Printed`. -/
theorem twoVar2_k2_repaired_witness :
    let A := OreExtension k2ScaleAlgHom (0 : SigmaDerivation k2ScaleAlgHom)
    let ι : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A :=
      (OreExtension.CAlgHom (σ := k2ScaleAlgHom) (δ := 0)).comp
        (OreExtension.CAlgHom (σ := AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) (δ := k2BaseDeriv))
    let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let a : Fin 2 → Fin 2 → ℚˣ := ![fun _ ↦ 1, fun _ ↦ u2]
    let p : Fin 2 → ℚ := ![1, 0]
    let c : Fin 2 → Fin 2 → ℚˣ := fun _ _ ↦ u2⁻¹
    ∃ (h : IsSkewPBWExtension ι.toRingHom 2 x) (_hs : IsTwoVarSkewPBW h a 0 p c 0 0),
      IsTwoVar2Table4Valid a 0 p c 0 0 ∧
      (∃ (νt : Fin 2 → (A ≃ₐ[ℚ] A)) (νx : Fin 2 → (A ≃ₐ[ℚ] A)),
        (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) ℚ), νt l (ι f) = ι f) ∧
        (∀ (l : Fin 2) (i : Fin 2), νt l (x i) = (a i l : ℚ) • x i) ∧
        (∀ (s : Fin 2) (f : MvPolynomial (Fin 2) ℚ),
          νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) 0 (a s 1) 0).symm f)) ∧
        (∀ s : Fin 2, νx s (x s) = x s) ∧
        (∀ s j : Fin 2, s < j → νx s (x j) = (c s j : ℚ) • x j) ∧
        (∀ s i : Fin 2, i < s → νx s (x i) = ((c i s)⁻¹ : ℚˣ) • x i) ∧
        (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
        (∀ (l : Fin 2) (s : Fin 2) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
        (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      IsDifferentiallySmooth ℚ A ∧
      ¬ IsTwoVar2Table4Printed a 0 p (fun i j ↦ (c i j : ℚ)) 0 0 := by
  dsimp only
  let ι1 := OreExtension.CAlgHom (σ := AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ)) (δ := k2BaseDeriv)
  let ι : MvPolynomial (Fin 2) ℚ →ₐ[ℚ]
      OreExtension k2ScaleAlgHom (0 : SigmaDerivation k2ScaleAlgHom) :=
    (OreExtension.CAlgHom (σ := k2ScaleAlgHom) (δ := 0)).comp ι1
  let h0 := oreExtension_isSkewPBWExtension (AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ))
    Function.injective_id k2BaseDeriv
  let u2invPoly : (MvPolynomial (Fin 2) ℚ)ˣ :=
    ⟨MvPolynomial.C (2⁻¹ : ℚ), MvPolynomial.C (2 : ℚ),
      by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one],
      by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one]⟩
  let hsnoc := oreExtension_isSkewPBWExtension_step h0 k2ScaleAlgHom k2ScaleAlgHom_injective 0
    (fun r ↦ ⟨mv2DiagAffineEndo (2 : ℚ) 0 2 0 r, by
      simp [k2ScaleAlgHom, OreExtension.CAlgHom_eq_C]⟩)
    (fun _ ↦ ⟨0, by simp⟩)
    (fun _ ↦ ⟨u2invPoly, 0, by
      simp [u2invPoly, k2ScaleAlgHom, OreExtension.CAlgHom_eq_C, Algebra.smul_def,
        OreExtension.algebraMap_apply, ← MvPolynomial.algebraMap_eq]⟩)
    (fun _ ↦ ⟨0, 0, by simp⟩)
  let x : Fin 2 → OreExtension k2ScaleAlgHom (0 : SigmaDerivation k2ScaleAlgHom) :=
    ![OreExtension.C OreExtension.X, OreExtension.X]
  have hx : Fin.snoc (fun (_ : Fin 1) ↦ (OreExtension.C OreExtension.X :
      OreExtension k2ScaleAlgHom (0 : SigmaDerivation k2ScaleAlgHom))) OreExtension.X = x := by
    ext i; fin_cases i <;> rfl
  let h : IsSkewPBWExtension ι.toRingHom 2 x := hx ▸ hsnoc
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let a : Fin 2 → Fin 2 → ℚˣ := ![fun _ ↦ 1, fun _ ↦ u2]
  let p : Fin 2 → ℚ := ![1, 0]
  let c : Fin 2 → Fin 2 → ℚˣ := fun _ _ ↦ u2⁻¹
  have hC : ∀ f : MvPolynomial (Fin 2) ℚ, ι f = OreExtension.C (OreExtension.C f) := fun f ↦ by
    simp [ι, ι1, OreExtension.CAlgHom_eq_C]
  have hs : IsTwoVarSkewPBW h a 0 p c 0 0 :=
    isTwoVarSkewPBW_of_generators h a 0 p c 0 0
      (fun i j ↦ by
        fin_cases i
        · change OreExtension.C OreExtension.X * ι (MvPolynomial.X j) =
            ((1 : ℚˣ) : ℚ) • (ι (MvPolynomial.X j) * OreExtension.C OreExtension.X) +
              (0 : ℚ) • OreExtension.C OreExtension.X + algebraMap ℚ _ (1 : ℚ)
          rw [hC, Units.val_one, one_smul, zero_smul, add_zero, map_one,
            ← OreExtension.C_mul, ← OreExtension.C_mul, OreExtension.X_mul_C, AlgHom.id_apply,
            map_add]
          have hj1 : k2BaseDeriv (MvPolynomial.X j : MvPolynomial (Fin 2) ℚ) = 1 := by
            fin_cases j
            · simp [k2BaseDeriv_apply, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            · simp [k2BaseDeriv_apply, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          rw [hj1, OreExtension.C_one, OreExtension.C_one]
        · change OreExtension.X * ι (MvPolynomial.X j) =
            (u2 : ℚ) • (ι (MvPolynomial.X j) * OreExtension.X) +
              (0 : ℚ) • OreExtension.X + algebraMap ℚ _ (0 : ℚ)
          rw [hC, zero_smul, add_zero, map_zero, add_zero, OreExtension.X_mul_C,
            SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
          have hσj : k2ScaleAlgHom (OreExtension.C (MvPolynomial.X j)) =
              (2 : ℚ) • OreExtension.C (MvPolynomial.X j) := by
            rw [k2ScaleAlgHom, OreExtension.liftAlgHom_C, AlgHom.comp_apply,
              OreExtension.CAlgHom_eq_C, Algebra.smul_def, OreExtension.algebraMap_apply,
              ← OreExtension.C_mul, MvPolynomial.algebraMap_eq]
            fin_cases j
            · change OreExtension.C (mv2DiagAffineEndo (2 : ℚ) 0 2 0 (MvPolynomial.X 0)) =
                OreExtension.C (MvPolynomial.C (2 : ℚ) * MvPolynomial.X 0)
              simp [mv2DiagAffineEndo_X_zero]
            · change OreExtension.C (mv2DiagAffineEndo (2 : ℚ) 0 2 0 (MvPolynomial.X 1)) =
                OreExtension.C (MvPolynomial.C (2 : ℚ) * MvPolynomial.X 1)
              simp [mv2DiagAffineEndo_X_one]
          rw [hσj, Units.val_mk0, map_smul, smul_mul_assoc])
      (fun i j hij ↦ by
        have hij' : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases hij' with ⟨rfl, rfl⟩
        rw [show x 1 = OreExtension.X from rfl, show x 0 = OreExtension.C OreExtension.X from rfl,
          show c 0 1 = u2⁻¹ from rfl, show (0 : Fin 2 → Fin 2 → ℚ) 0 1 = 0 from rfl,
          show (0 : Fin 2 → Fin 2 → Fin 2 → ℚ) 0 1 = 0 from rfl,
          map_zero, add_zero]
        simp_rw [Pi.zero_apply, zero_smul]
        rw [Finset.sum_const_zero, add_zero, OreExtension.X_mul_C]
        have hσx : k2ScaleAlgHom OreExtension.X = (2⁻¹ : ℚ) • OreExtension.X := by
          simp [k2ScaleAlgHom]
        rw [hσx, map_smul, smul_mul_assoc, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
          add_zero, Units.val_inv_eq_inv_val, Units.val_mk0])
  have hval : IsTwoVar2Table4Valid a 0 p c 0 0 := by
    rw [isTwoVar2Table4Valid_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ?_))))))))))
    refine ⟨rfl, rfl, by norm_num [a, u2], by norm_num [a, u2],
      Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩ :=
    twoVar2_table4_auto_and_comm hs hval
  have hsm := twoVar2_table4_isDifferentiallySmooth hs hval
  refine ⟨h, hs, hval, ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self,
    fun s j hsj ↦ by simpa [c, u2] using hνx_lt s j hsj,
    fun s i his ↦ by simpa [c, u2] using hνx_gt s i his, htt, htx, hxx⟩, hsm, ?_⟩
  intro hprt
  rw [isTwoVar2Table4Printed_iff] at hprt
  rcases hprt with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 |
      h15 | h16
  · norm_num [a, u2] at h1
  · norm_num [a, u2] at h2
  · norm_num [a, u2] at h3
  · norm_num [a, u2] at h4
  · norm_num [a, u2] at h5
  · norm_num [a, u2] at h6
  · norm_num [a, u2] at h7
  · norm_num [a, u2] at h8
  · norm_num [a, u2] at h9
  · norm_num [a, u2] at h10
  · rcases h11.2.2.2.2 with ⟨hp0, _⟩ | ⟨_, _, _, _, _, _, hc_eq⟩
    · norm_num [p] at hp0
    · norm_num [c, a, u2] at hc_eq
  · norm_num [a, u2] at h12
  · norm_num [a, u2] at h13
  · norm_num [a, u2] at h14
  · norm_num [a, u2] at h15
  · norm_num [a, u2] at h16

/-- Inverse-affine scaling automorphism on the first Ore step for the repaired `(g₂)` and `(j₂)`
witnesses (`x₂ x₁ = x₁ x₂ + 1`, `x₂` twists by `e₀⁻¹`). -/
noncomputable def invAffineScale (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
    OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom) →ₐ[ℚ]
    OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom) :=
  OreExtension.liftAlgHom (OreExtension.CAlgHom.comp e₀.symm.toAlgHom) OreExtension.X fun f ↦ by
    simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    have h1 : e₀.toAlgHom (e₀.symm.toAlgHom f) = f := e₀.apply_symm_apply f
    have h2 : e₀.symm.toAlgHom (e₀.toAlgHom f) = f := e₀.symm_apply_apply f
    rw [h1, h2]

private noncomputable def invAffineScaleInv
    (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
    OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom) →ₐ[ℚ]
    OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom) :=
  OreExtension.liftAlgHom (OreExtension.CAlgHom.comp e₀.toAlgHom) OreExtension.X fun f ↦ by
    simp only [AlgHom.comp_apply, OreExtension.CAlgHom_eq_C, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]

private lemma invAffineScale_injective
    (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
    Function.Injective (invAffineScale e₀) := by
  have hcomp : (invAffineScaleInv e₀).comp (invAffineScale e₀) = AlgHom.id ℚ _ := by
    apply OreExtension.algHom_ext
    · intro f
      simp only [AlgHom.comp_apply, invAffineScale, OreExtension.liftAlgHom_C,
        OreExtension.CAlgHom_eq_C, invAffineScaleInv, AlgHom.id_apply]
      congr 1
      exact e₀.apply_symm_apply f
    · simp [invAffineScale, invAffineScaleInv]
  exact Function.LeftInverse.injective (AlgHom.congr_fun hcomp)

private noncomputable def invAffineΦ0
    (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ]
      Matrix (Fin 2) (Fin 2) (OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom)) where
  toFun f := !![OreExtension.C (e₀.symm f), 0; 0, OreExtension.C f]
  map_one' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' f g := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, OreExtension.C_mul]
  map_zero' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' f g := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [map_add]
  commutes' r := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j
    · change OreExtension.C (e₀.symm (algebraMap ℚ _ r)) = algebraMap ℚ _ r
      rw [e₀.symm.commutes, OreExtension.algebraMap_apply]
    · simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply]
    · change OreExtension.C (algebraMap ℚ _ r) = algebraMap ℚ _ r
      rw [OreExtension.algebraMap_apply]

private lemma mat2_ext_t4 {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- `2 × 2` matrix representation constructing the `invAffineScale e₀`-derivation with `δ₁(X) = 1`
for the repaired `(g₂)` and `(j₂)` witnesses. -/
noncomputable def invAffineMatrix
    (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
    OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom) →ₐ[ℚ]
    Matrix (Fin 2) (Fin 2) (OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom)) :=
  let R1 := OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom)
  let ΦX : Matrix (Fin 2) (Fin 2) R1 := !![OreExtension.X, 1; 0, OreExtension.X]
  OreExtension.liftAlgHom (invAffineΦ0 e₀) ΦX fun f ↦ by
    rw [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    refine mat2_ext_t4 ?_ ?_ ?_ ?_
    · have h00l : (ΦX * invAffineΦ0 e₀ f) 0 0 = OreExtension.X * OreExtension.C (e₀.symm f) := by
        simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h00r : (invAffineΦ0 e₀ (e₀.toAlgHom f) * ΦX) 0 0 =
          OreExtension.C (e₀.symm (e₀ f)) * OreExtension.X := by
        simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00l, h00r, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
        add_zero]
      exact congrArg (fun u ↦ OreExtension.C u * OreExtension.X)
        ((e₀.apply_symm_apply f).trans (e₀.symm_apply_apply f).symm)
    · have h01l : (ΦX * invAffineΦ0 e₀ f) 0 1 = OreExtension.C f := by
        simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h01r : (invAffineΦ0 e₀ (e₀.toAlgHom f) * ΦX) 0 1 =
          OreExtension.C (e₀.symm (e₀ f)) := by
        simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01l, h01r, e₀.symm_apply_apply f]
    · simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
    · have h11l : (ΦX * invAffineΦ0 e₀ f) 1 1 = OreExtension.X * OreExtension.C f := by
        simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h11r : (invAffineΦ0 e₀ (e₀.toAlgHom f) * ΦX) 1 1 =
          OreExtension.C (e₀ f) * OreExtension.X := by
        simp [ΦX, invAffineΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h11l, h11r, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero,
        add_zero]
      rfl

private lemma invAffineMatrix_C (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ)
    (f : MvPolynomial (Fin 2) ℚ) :
    invAffineMatrix e₀ (OreExtension.C f) = invAffineΦ0 e₀ f :=
  OreExtension.liftAlgHom_C _ _ _ f

private lemma invAffineMatrix_X (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ) :
    invAffineMatrix e₀ OreExtension.X = !![OreExtension.X, 1; 0, OreExtension.X] :=
  OreExtension.liftAlgHom_X _ _ _

private lemma invAffineMatrix_10 (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ)
    (u : OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom)) :
    invAffineMatrix e₀ u 1 0 = 0 := by
  induction u using OreExtension.induction_on_mul with
  | C f => simp [invAffineMatrix_C, invAffineΦ0]
  | X => simp [invAffineMatrix_X]
  | add _ _ ha hb => simp [ha, hb]
  | mul _ _ ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

/-- Top-left entry `(0, 0)` of `invAffineMatrix e₀` equals `invAffineScale e₀`. -/
theorem invAffineMatrix_00 (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ)
    (r : OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom)) :
    invAffineMatrix e₀ r 0 0 = invAffineScale e₀ r := by
  induction r using OreExtension.induction_on_mul with
  | C f => simp [invAffineMatrix_C, invAffineΦ0, invAffineScale, OreExtension.CAlgHom_eq_C]
  | X => simp [invAffineMatrix_X, invAffineScale]
  | add _ _ hp hq => simp [hp, hq]
  | mul a b hp hq => simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq, invAffineMatrix_10 e₀ b]

/-- Bottom-right entry `(1, 1)` of `invAffineMatrix e₀` equals the identity. -/
theorem invAffineMatrix_11 (e₀ : MvPolynomial (Fin 2) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 2) ℚ)
    (r : OreExtension e₀.toAlgHom (0 : SigmaDerivation e₀.toAlgHom)) :
    invAffineMatrix e₀ r 1 1 = r := by
  induction r using OreExtension.induction_on_mul with
  | C f => simp [invAffineMatrix_C, invAffineΦ0]
  | X => simp [invAffineMatrix_X]
  | add _ _ hp hq => simp [hp, hq]
  | mul a b hp hq => simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq, invAffineMatrix_10 e₀ a]

/-- Repaired Table 4 `(g₂)` witness (`L1654`): explicit two-step Ore extension over `ℚ[t₁, t₂]`
with `a₀ = ![2, 1], b₀ = ![1, 0], a₁ = ![2⁻¹, 1], b₁ = ![-2⁻¹, 0], p = 0, c₀₁ = 1, q₀ = 1, q_k = 0`.
It satisfies `IsTwoVarSkewPBW`, `IsTwoVar2Table4Valid`, commuting automorphisms, and differential
smoothness while refuting both `(g₂)` typos (`b₂₁ = -a₂₁₁⁻¹ b₁₁` and `q₀ ≠ 0 → c = 0`) in
`IsTwoVar2Table4Printed`. -/
theorem twoVar2_g2_repaired_witness :
    let e₀ := mv2DiagAffineEquiv (Units.mk0 (2 : ℚ) (by norm_num)) (1 : ℚ) (1 : ℚˣ) (0 : ℚ)
    let δ1 : SigmaDerivation (invAffineScale e₀) :=
      TauCeti.SigmaDerivation.ofMatrix (invAffineMatrix e₀) (invAffineMatrix_00 e₀)
        (invAffineMatrix_11 e₀)
    let A := OreExtension (invAffineScale e₀) δ1
    let ι : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A :=
      (OreExtension.CAlgHom (σ := invAffineScale e₀) (δ := δ1)).comp
        (OreExtension.CAlgHom (σ := e₀.toAlgHom) (δ := 0))
    let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let a : Fin 2 → Fin 2 → ℚˣ := ![![u2, 1], ![u2⁻¹, 1]]
    let b : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![-2⁻¹, 0]]
    let q0 : Fin 2 → Fin 2 → ℚ := fun _ _ ↦ 1
    ∃ (h : IsSkewPBWExtension ι.toRingHom 2 x) (_hs : IsTwoVarSkewPBW h a b 0 1 q0 0),
      IsTwoVar2Table4Valid a b 0 1 q0 0 ∧
      (∃ (νt : Fin 2 → (A ≃ₐ[ℚ] A)) (νx : Fin 2 → (A ≃ₐ[ℚ] A)),
        (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) ℚ), νt l (ι f) = ι f) ∧
        (∀ (l : Fin 2) (i : Fin 2), νt l (x i) = (a i l : ℚ) • x i) ∧
        (∀ (s : Fin 2) (f : MvPolynomial (Fin 2) ℚ),
          νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
        (∀ s : Fin 2, νx s (x s) = x s) ∧
        (∀ s j : Fin 2, s < j → νx s (x j) = x j) ∧
        (∀ s i : Fin 2, i < s → νx s (x i) = x i) ∧
        (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
        (∀ (l : Fin 2) (s : Fin 2) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
        (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      IsDifferentiallySmooth ℚ A ∧
      ¬ IsTwoVar2Table4Printed a b 0 (fun _ _ ↦ (1 : ℚ)) q0 0 := by
  dsimp only
  let e₀ := mv2DiagAffineEquiv (Units.mk0 (2 : ℚ) (by norm_num)) (1 : ℚ) (1 : ℚˣ) (0 : ℚ)
  let δ1 : SigmaDerivation (invAffineScale e₀) :=
    TauCeti.SigmaDerivation.ofMatrix (invAffineMatrix e₀) (invAffineMatrix_00 e₀)
      (invAffineMatrix_11 e₀)
  let A := OreExtension (invAffineScale e₀) δ1
  let ι1 := OreExtension.CAlgHom (σ := e₀.toAlgHom) (δ := (0 : SigmaDerivation e₀.toAlgHom))
  let ι : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A :=
    (OreExtension.CAlgHom (σ := invAffineScale e₀) (δ := δ1)).comp ι1
  let h0 := oreExtension_isSkewPBWExtension e₀.toAlgHom e₀.injective 0
  let hsnoc := oreExtension_isSkewPBWExtension_step h0 (invAffineScale e₀)
    (invAffineScale_injective e₀) δ1
    (fun r ↦ ⟨e₀.symm r, by simp [invAffineScale, OreExtension.CAlgHom_eq_C]⟩)
    (fun _ ↦ ⟨0, by simp [δ1, invAffineMatrix_C, invAffineΦ0]⟩)
    (fun _ ↦ ⟨1, 0, by simp [invAffineScale]⟩)
    (fun _ ↦ ⟨1, 0, by simp [δ1, invAffineMatrix_X]⟩)
  let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
  have hx :
      Fin.snoc (fun (_ : Fin 1) ↦ (OreExtension.C OreExtension.X : A)) OreExtension.X = x := by
    ext i; fin_cases i <;> rfl
  let h : IsSkewPBWExtension ι.toRingHom 2 x := hx ▸ hsnoc
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let a : Fin 2 → Fin 2 → ℚˣ := ![![u2, 1], ![u2⁻¹, 1]]
  let b : Fin 2 → Fin 2 → ℚ := ![![1, 0], ![-2⁻¹, 0]]
  let q0 : Fin 2 → Fin 2 → ℚ := fun _ _ ↦ 1
  have hC : ∀ f : MvPolynomial (Fin 2) ℚ, ι f = OreExtension.C (OreExtension.C f) := fun f ↦ by
    simp [ι, ι1, OreExtension.CAlgHom_eq_C]
  have hAlg : ∀ r : ℚ, algebraMap ℚ A r = OreExtension.C (OreExtension.C (MvPolynomial.C r)) :=
    fun r ↦ by
      rw [OreExtension.algebraMap_apply, OreExtension.algebraMap_apply, MvPolynomial.algebraMap_eq]
  have hs : IsTwoVarSkewPBW h a b 0 1 q0 0 :=
    isTwoVarSkewPBW_of_generators h a b 0 1 q0 0
      (fun i j ↦ by
        fin_cases i
        · change x 0 * ι (MvPolynomial.X j) =
            (a 0 j : ℚ) • (ι (MvPolynomial.X j) * x 0) + b 0 j • x 0 + algebraMap ℚ A (0 : ℚ)
          have hx0 : x 0 = OreExtension.C OreExtension.X := rfl
          have ha0 : ∀ l : Fin 2, a 0 l = if l = 0 then u2 else 1 := fun l ↦ by
            fin_cases l <;> rfl
          have hb0 : ∀ l : Fin 2, b 0 l = if l = 0 then 1 else 0 := fun l ↦ by
            fin_cases l <;> rfl
          rw [hx0, hC, map_zero, add_zero, Algebra.smul_def, Algebra.smul_def, ha0, hb0]
          fin_cases j
          · change OreExtension.C OreExtension.X *
                OreExtension.C (OreExtension.C (MvPolynomial.X 0)) =
              algebraMap ℚ A (u2 : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 0)) *
                  OreExtension.C OreExtension.X) +
                algebraMap ℚ A 1 * OreExtension.C OreExtension.X
            dsimp only [e₀, u2]
            rw [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
              Pi.zero_apply, map_zero, add_zero, AlgEquiv.coe_toAlgHom,
              mv2DiagAffineEquiv_X_zero, Units.val_mk0]
            simp only [map_add, OreExtension.C_mul, add_mul, hAlg, mul_assoc]
          · change OreExtension.C OreExtension.X *
                OreExtension.C (OreExtension.C (MvPolynomial.X 1)) =
              algebraMap ℚ A ((1 : ℚˣ) : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 1)) *
                  OreExtension.C OreExtension.X) +
                algebraMap ℚ A 0 * OreExtension.C OreExtension.X
            dsimp only [e₀]
            rw [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
              Pi.zero_apply, map_zero, add_zero, AlgEquiv.coe_toAlgHom,
              mv2DiagAffineEquiv_X_one, Units.val_one, map_one, map_zero, add_zero, one_mul]
            simp [hAlg]
        · change x 1 * ι (MvPolynomial.X j) =
            (a 1 j : ℚ) • (ι (MvPolynomial.X j) * x 1) + b 1 j • x 1 + algebraMap ℚ A (0 : ℚ)
          have hx1 : x 1 = OreExtension.X := rfl
          have ha1 : ∀ l : Fin 2, a 1 l = if l = 0 then u2⁻¹ else 1 := fun l ↦ by
            fin_cases l <;> rfl
          have hb1 : ∀ l : Fin 2, b 1 l = if l = 0 then -2⁻¹ else 0 := fun l ↦ by
            fin_cases l <;> rfl
          have hσj : invAffineScale e₀ (OreExtension.C (MvPolynomial.X j)) =
              OreExtension.C (e₀.symm (MvPolynomial.X j)) := by
            simp [invAffineScale, OreExtension.CAlgHom_eq_C]
          have hδj : δ1 (OreExtension.C (MvPolynomial.X j)) = 0 := by
            simp [δ1, invAffineMatrix_C, invAffineΦ0]
          rw [hx1, hC, map_zero, add_zero, OreExtension.X_mul_C, hσj, hδj, map_zero, add_zero,
            Algebra.smul_def, Algebra.smul_def, ha1, hb1]
          fin_cases j
          · change OreExtension.C (OreExtension.C (e₀.symm (MvPolynomial.X 0))) *
                OreExtension.X =
              algebraMap ℚ A ((u2⁻¹ : ℚˣ) : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 0)) * OreExtension.X) +
                algebraMap ℚ A (-2⁻¹) * OreExtension.X
            dsimp only [e₀, u2]
            rw [mv2DiagAffineEquiv_symm_X_zero, Units.val_inv_eq_inv_val, Units.val_mk0,
              mul_sub, MvPolynomial.C_1, mul_one, sub_eq_add_neg, ← map_neg]
            simp only [map_add, OreExtension.C_mul, add_mul, hAlg, mul_assoc]
          · change OreExtension.C (OreExtension.C (e₀.symm (MvPolynomial.X 1))) *
                OreExtension.X =
              algebraMap ℚ A ((1 : ℚˣ) : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 1)) * OreExtension.X) +
                algebraMap ℚ A 0 * OreExtension.X
            dsimp only [e₀]
            rw [mv2DiagAffineEquiv_symm_X_one, inv_one, Units.val_one]
            simp [hAlg])
      (fun i j hij ↦ by
        have hij' : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases hij' with ⟨rfl, rfl⟩
        have hx0 : x 0 = OreExtension.C OreExtension.X := rfl
        have hx1 : x 1 = OreExtension.X := rfl
        have hσx : invAffineScale e₀ OreExtension.X = OreExtension.X := by simp [invAffineScale]
        have hδx : δ1 OreExtension.X = 1 := by simp [δ1, invAffineMatrix_X]
        change x 1 * x 0 = ((1 : ℚˣ) : ℚ) • (x 0 * x 1) + algebraMap ℚ A 1 +
          ∑ r : Fin 2, (0 : ℚ) • x r
        rw [hx1, hx0, Units.val_one, one_smul, map_one]
        simp_rw [zero_smul]
        rw [Finset.sum_const_zero, add_zero, OreExtension.X_mul_C, hσx, hδx, OreExtension.C_one])
  have hval : IsTwoVar2Table4Valid a b 0 1 q0 0 := by
    rw [isTwoVar2Table4Valid_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))
    refine ⟨by norm_num [a, u2], rfl, by norm_num [a, u2], rfl, rfl, rfl, rfl, rfl, Or.inr ?_⟩
    exact ⟨by ext; norm_num [a, u2], by norm_num [b, a, u2], Or.inr rfl⟩
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩ :=
    twoVar2_table4_auto_and_comm hs hval
  have hsm := twoVar2_table4_isDifferentiallySmooth hs hval
  refine ⟨h, hs, hval, ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self,
    fun s j hsj ↦ by simpa using hνx_lt s j hsj,
    fun s i his ↦ by simpa using hνx_gt s i his, htt, htx, hxx⟩, hsm, ?_⟩
  intro hprt
  rw [isTwoVar2Table4Printed_iff] at hprt
  rcases hprt with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 |
      h15 | h16
  · norm_num [a, u2] at h1
  · norm_num [a, u2] at h2
  · norm_num [a, u2] at h3
  · norm_num [a, u2] at h4
  · norm_num [a, u2] at h5
  · norm_num [a, u2] at h6
  · rcases h7.2.2.2.2.2.2.2.2 with ⟨hq, _⟩ | ⟨_, hb, hqc⟩
    · norm_num [q0] at hq
    · rcases hqc with hq | hc
      · norm_num [q0] at hq
      · norm_num at hc
  · norm_num [a, u2] at h8
  · norm_num [a, u2] at h9
  · norm_num [a, u2] at h10
  · norm_num [a, u2] at h11
  · norm_num [a, u2] at h12
  · norm_num [a, u2] at h13
  · norm_num [a, u2] at h14
  · norm_num [a, u2] at h15
  · norm_num [a, u2] at h16

/-- Repaired Table 4 `(j₂)` witness (`L1661`): symmetric two-step Ore extension over `ℚ[t₁, t₂]`
with `a₀ = ![1, 2], b₀ = ![0, 1], a₁ = ![1, 2⁻¹], b₁ = ![0, -2⁻¹], p = 0, c₀₁ = 1, q₀ = 1, q_k = 0`.
It satisfies `IsTwoVarSkewPBW`, `IsTwoVar2Table4Valid`, commuting automorphisms, and differential
smoothness while refuting both `(j₂)` typos (`b₁₂ = -a₁₂₂⁻¹ b₂₂` and `q₀ ≠ 0 → c = 0`) in
`IsTwoVar2Table4Printed`. -/
theorem twoVar2_j2_repaired_witness :
    let e₀ := mv2DiagAffineEquiv (1 : ℚˣ) (0 : ℚ) (Units.mk0 (2 : ℚ) (by norm_num)) (1 : ℚ)
    let δ1 : SigmaDerivation (invAffineScale e₀) :=
      TauCeti.SigmaDerivation.ofMatrix (invAffineMatrix e₀) (invAffineMatrix_00 e₀)
        (invAffineMatrix_11 e₀)
    let A := OreExtension (invAffineScale e₀) δ1
    let ι : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A :=
      (OreExtension.CAlgHom (σ := invAffineScale e₀) (δ := δ1)).comp
        (OreExtension.CAlgHom (σ := e₀.toAlgHom) (δ := 0))
    let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let a : Fin 2 → Fin 2 → ℚˣ := ![![1, u2], ![1, u2⁻¹]]
    let b : Fin 2 → Fin 2 → ℚ := ![![0, 1], ![0, -2⁻¹]]
    let q0 : Fin 2 → Fin 2 → ℚ := fun _ _ ↦ 1
    ∃ (h : IsSkewPBWExtension ι.toRingHom 2 x) (_hs : IsTwoVarSkewPBW h a b 0 1 q0 0),
      IsTwoVar2Table4Valid a b 0 1 q0 0 ∧
      (∃ (νt : Fin 2 → (A ≃ₐ[ℚ] A)) (νx : Fin 2 → (A ≃ₐ[ℚ] A)),
        (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) ℚ), νt l (ι f) = ι f) ∧
        (∀ (l : Fin 2) (i : Fin 2), νt l (x i) = (a i l : ℚ) • x i) ∧
        (∀ (s : Fin 2) (f : MvPolynomial (Fin 2) ℚ),
          νx s (ι f) = ι ((mv2DiagAffineEquiv (a s 0) (b s 0) (a s 1) (b s 1)).symm f)) ∧
        (∀ s : Fin 2, νx s (x s) = x s) ∧
        (∀ s j : Fin 2, s < j → νx s (x j) = x j) ∧
        (∀ s i : Fin 2, i < s → νx s (x i) = x i) ∧
        (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
        (∀ (l : Fin 2) (s : Fin 2) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
        (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      IsDifferentiallySmooth ℚ A ∧
      ¬ IsTwoVar2Table4Printed a b 0 (fun _ _ ↦ (1 : ℚ)) q0 0 := by
  dsimp only
  let e₀ := mv2DiagAffineEquiv (1 : ℚˣ) (0 : ℚ) (Units.mk0 (2 : ℚ) (by norm_num)) (1 : ℚ)
  let δ1 : SigmaDerivation (invAffineScale e₀) :=
    TauCeti.SigmaDerivation.ofMatrix (invAffineMatrix e₀) (invAffineMatrix_00 e₀)
      (invAffineMatrix_11 e₀)
  let A := OreExtension (invAffineScale e₀) δ1
  let ι1 := OreExtension.CAlgHom (σ := e₀.toAlgHom) (δ := (0 : SigmaDerivation e₀.toAlgHom))
  let ι : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] A :=
    (OreExtension.CAlgHom (σ := invAffineScale e₀) (δ := δ1)).comp ι1
  let h0 := oreExtension_isSkewPBWExtension e₀.toAlgHom e₀.injective 0
  let hsnoc := oreExtension_isSkewPBWExtension_step h0 (invAffineScale e₀)
    (invAffineScale_injective e₀) δ1
    (fun r ↦ ⟨e₀.symm r, by simp [invAffineScale, OreExtension.CAlgHom_eq_C]⟩)
    (fun _ ↦ ⟨0, by simp [δ1, invAffineMatrix_C, invAffineΦ0]⟩)
    (fun _ ↦ ⟨1, 0, by simp [invAffineScale]⟩)
    (fun _ ↦ ⟨1, 0, by simp [δ1, invAffineMatrix_X]⟩)
  let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
  have hx :
      Fin.snoc (fun (_ : Fin 1) ↦ (OreExtension.C OreExtension.X : A)) OreExtension.X = x := by
    ext i; fin_cases i <;> rfl
  let h : IsSkewPBWExtension ι.toRingHom 2 x := hx ▸ hsnoc
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let a : Fin 2 → Fin 2 → ℚˣ := ![![1, u2], ![1, u2⁻¹]]
  let b : Fin 2 → Fin 2 → ℚ := ![![0, 1], ![0, -2⁻¹]]
  let q0 : Fin 2 → Fin 2 → ℚ := fun _ _ ↦ 1
  have hC : ∀ f : MvPolynomial (Fin 2) ℚ, ι f = OreExtension.C (OreExtension.C f) := fun f ↦ by
    simp [ι, ι1, OreExtension.CAlgHom_eq_C]
  have hAlg : ∀ r : ℚ, algebraMap ℚ A r = OreExtension.C (OreExtension.C (MvPolynomial.C r)) :=
    fun r ↦ by
      rw [OreExtension.algebraMap_apply, OreExtension.algebraMap_apply, MvPolynomial.algebraMap_eq]
  have hs : IsTwoVarSkewPBW h a b 0 1 q0 0 :=
    isTwoVarSkewPBW_of_generators h a b 0 1 q0 0
      (fun i j ↦ by
        fin_cases i
        · change x 0 * ι (MvPolynomial.X j) =
            (a 0 j : ℚ) • (ι (MvPolynomial.X j) * x 0) + b 0 j • x 0 + algebraMap ℚ A (0 : ℚ)
          have hx0 : x 0 = OreExtension.C OreExtension.X := rfl
          have ha0 : ∀ l : Fin 2, a 0 l = if l = 0 then 1 else u2 := fun l ↦ by
            fin_cases l <;> rfl
          have hb0 : ∀ l : Fin 2, b 0 l = if l = 0 then 0 else 1 := fun l ↦ by
            fin_cases l <;> rfl
          rw [hx0, hC, map_zero, add_zero, Algebra.smul_def, Algebra.smul_def, ha0, hb0]
          fin_cases j
          · change OreExtension.C OreExtension.X *
                OreExtension.C (OreExtension.C (MvPolynomial.X 0)) =
              algebraMap ℚ A ((1 : ℚˣ) : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 0)) *
                  OreExtension.C OreExtension.X) +
                algebraMap ℚ A 0 * OreExtension.C OreExtension.X
            dsimp only [e₀]
            rw [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
              Pi.zero_apply, map_zero, add_zero, AlgEquiv.coe_toAlgHom,
              mv2DiagAffineEquiv_X_zero, Units.val_one, map_one, map_zero, add_zero, one_mul]
            simp [hAlg]
          · change OreExtension.C OreExtension.X *
                OreExtension.C (OreExtension.C (MvPolynomial.X 1)) =
              algebraMap ℚ A (u2 : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 1)) *
                  OreExtension.C OreExtension.X) +
                algebraMap ℚ A 1 * OreExtension.C OreExtension.X
            dsimp only [e₀, u2]
            rw [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
              Pi.zero_apply, map_zero, add_zero, AlgEquiv.coe_toAlgHom,
              mv2DiagAffineEquiv_X_one, Units.val_mk0]
            simp only [map_add, OreExtension.C_mul, add_mul, hAlg, mul_assoc]
        · change x 1 * ι (MvPolynomial.X j) =
            (a 1 j : ℚ) • (ι (MvPolynomial.X j) * x 1) + b 1 j • x 1 + algebraMap ℚ A (0 : ℚ)
          have hx1 : x 1 = OreExtension.X := rfl
          have ha1 : ∀ l : Fin 2, a 1 l = if l = 0 then 1 else u2⁻¹ := fun l ↦ by
            fin_cases l <;> rfl
          have hb1 : ∀ l : Fin 2, b 1 l = if l = 0 then 0 else -2⁻¹ := fun l ↦ by
            fin_cases l <;> rfl
          have hσj : invAffineScale e₀ (OreExtension.C (MvPolynomial.X j)) =
              OreExtension.C (e₀.symm (MvPolynomial.X j)) := by
            simp [invAffineScale, OreExtension.CAlgHom_eq_C]
          have hδj : δ1 (OreExtension.C (MvPolynomial.X j)) = 0 := by
            simp [δ1, invAffineMatrix_C, invAffineΦ0]
          rw [hx1, hC, map_zero, add_zero, OreExtension.X_mul_C, hσj, hδj, map_zero, add_zero,
            Algebra.smul_def, Algebra.smul_def, ha1, hb1]
          fin_cases j
          · change OreExtension.C (OreExtension.C (e₀.symm (MvPolynomial.X 0))) *
                OreExtension.X =
              algebraMap ℚ A ((1 : ℚˣ) : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 0)) * OreExtension.X) +
                algebraMap ℚ A 0 * OreExtension.X
            dsimp only [e₀]
            rw [mv2DiagAffineEquiv_symm_X_zero, inv_one, Units.val_one]
            simp [hAlg]
          · change OreExtension.C (OreExtension.C (e₀.symm (MvPolynomial.X 1))) *
                OreExtension.X =
              algebraMap ℚ A ((u2⁻¹ : ℚˣ) : ℚ) *
                (OreExtension.C (OreExtension.C (MvPolynomial.X 1)) * OreExtension.X) +
                algebraMap ℚ A (-2⁻¹) * OreExtension.X
            dsimp only [e₀, u2]
            rw [mv2DiagAffineEquiv_symm_X_one, Units.val_inv_eq_inv_val, Units.val_mk0,
              mul_sub, MvPolynomial.C_1, mul_one, sub_eq_add_neg, ← map_neg]
            simp only [map_add, OreExtension.C_mul, add_mul, hAlg, mul_assoc])
      (fun i j hij ↦ by
        have hij' : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases hij' with ⟨rfl, rfl⟩
        have hx0 : x 0 = OreExtension.C OreExtension.X := rfl
        have hx1 : x 1 = OreExtension.X := rfl
        have hσx : invAffineScale e₀ OreExtension.X = OreExtension.X := by simp [invAffineScale]
        have hδx : δ1 OreExtension.X = 1 := by simp [δ1, invAffineMatrix_X]
        change x 1 * x 0 = ((1 : ℚˣ) : ℚ) • (x 0 * x 1) + algebraMap ℚ A 1 +
          ∑ r : Fin 2, (0 : ℚ) • x r
        rw [hx1, hx0, Units.val_one, one_smul, map_one]
        simp_rw [zero_smul]
        rw [Finset.sum_const_zero, add_zero, OreExtension.X_mul_C, hσx, hδx, OreExtension.C_one])
  have hval : IsTwoVar2Table4Valid a b 0 1 q0 0 := by
    rw [isTwoVar2Table4Valid_iff]
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ?_)))))))))
    refine ⟨rfl, by norm_num [a, u2], rfl, by norm_num [a, u2], rfl, rfl, rfl, rfl, Or.inr ?_⟩
    exact ⟨by ext; norm_num [a, u2], by norm_num [b, a, u2], Or.inr rfl⟩
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩ :=
    twoVar2_table4_auto_and_comm hs hval
  have hsm := twoVar2_table4_isDifferentiallySmooth hs hval
  refine ⟨h, hs, hval, ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self,
    fun s j hsj ↦ by simpa using hνx_lt s j hsj,
    fun s i his ↦ by simpa using hνx_gt s i his, htt, htx, hxx⟩, hsm, ?_⟩
  intro hprt
  rw [isTwoVar2Table4Printed_iff] at hprt
  rcases hprt with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 |
      h15 | h16
  · norm_num [a, u2] at h1
  · norm_num [a, u2] at h2
  · norm_num [a, u2] at h3
  · norm_num [a, u2] at h4
  · norm_num [a, u2] at h5
  · norm_num [a, u2] at h6
  · norm_num [a, u2] at h7
  · norm_num [a, u2] at h8
  · norm_num [a, u2] at h9
  · rcases h10.2.2.2.2.2.2.2.2 with ⟨hq, _⟩ | ⟨_, hb, hqc⟩
    · norm_num [q0] at hq
    · rcases hqc with hq | hc
      · norm_num [q0] at hq
      · norm_num at hc
  · norm_num [a, u2] at h11
  · norm_num [a, u2] at h12
  · norm_num [a, u2] at h13
  · norm_num [a, u2] at h14
  · norm_num [a, u2] at h15
  · norm_num [a, u2] at h16

end Erratum4_Table4

end Papers.arxiv_2409_18947
