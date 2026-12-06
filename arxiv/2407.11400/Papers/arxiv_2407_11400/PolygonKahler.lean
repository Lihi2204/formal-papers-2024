module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumalya Joardar, Atibur Rahaman, "Twisted
   edge Laplacians on finite graphs from a K\"{a}hler structure", arXiv:2407.11400,
   https://arxiv.org/abs/2407.11400v1, DOI: https://doi.org/10.1016/j.geomphys.2025.105719.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.QuantumKahler.Kahler
public import Mathlib.Data.ZMod.Basic

/-!
# Kähler Structure on Finite Points from the Bidirected Polygon

This module formalizes Section 2 of Joardar and Rahaman (*Twisted Edge Laplacians on finite
graphs from
a Kähler structure*, `arXiv:2407.11400v1`):

- `PolygonForm n`: the $2$-dimensional differential calculus over `C(V) = (ZMod n → ℂ)`
  associated with the bidirected $n$-gon (`deg0`, `deg10`, `deg01`, `deg11`).
- `polygonCalculus n`, `polygonAlmostComplex n`, `isIntegrable_polygonAlmostComplex`: the
  `*`-differential calculus and integrable almost complex structure on `PolygonForm n`.
- `polygonKappa n`, `polygonKahler n`: the Kähler form
  $\kappa = i \sum_{\mu} \xi_{\mu \to \mu - 1} \wedge \xi_{\mu - 1 \to \mu}$ and its complex
  dimension-$1$ Kähler structure.
- `polygon_primitiveForms_zero`, `polygon_primitiveBidegree_10`, `polygon_primitiveBidegree_01`,
  `polygon_primitiveForms_two`, and `polygon_hodgeStar_*`: primitive forms and Hodge star formulas.
- `polygon_kahlerMetric_apply`, `polygon_kahlerMetric_isPositiveDefinite`: explicit coordinate
  formula and positive-definiteness of $g_\kappa$.
-/

@[expose] public section

open MulOpposite QuantumKahler
open scoped BigOperators DirectSum

namespace Papers.arxiv_2407_11400

noncomputable section

/-- Differential forms on the bidirected `n`-gon over `V = ZMod n`, decomposed into degree `0`,
`(1, 0)` (coefficients of `ξ_{μ → μ+1}`), `(0, 1)` (coefficients of `ξ_{μ+1 → μ}`), and `(1, 1)`
(coefficients of `ξ_{μ → μ-1} ∧ ξ_{μ-1 → μ}`). -/
@[ext] structure PolygonForm (n : ℕ) where
  /-- Degree-`0` component `f : ZMod n → ℂ`. -/
  deg0 : ZMod n → ℂ
  /-- Bidegree-`(1, 0)` component, coefficient of `ξ_{μ → μ+1}`. -/
  deg10 : ZMod n → ℂ
  /-- Bidegree-`(0, 1)` component, coefficient of `ξ_{μ+1 → μ}`. -/
  deg01 : ZMod n → ℂ
  /-- Bidegree-`(1, 1)` component, coefficient of `ξ_{μ → μ-1} ∧ ξ_{μ-1 → μ}`. -/
  deg11 : ZMod n → ℂ

namespace PolygonForm

variable {n : ℕ}

instance instZero : Zero (PolygonForm n) := ⟨⟨0, 0, 0, 0⟩⟩
instance instAdd : Add (PolygonForm n) :=
  ⟨fun ω η ↦ ⟨ω.deg0 + η.deg0, ω.deg10 + η.deg10, ω.deg01 + η.deg01, ω.deg11 + η.deg11⟩⟩
instance instNeg : Neg (PolygonForm n) := ⟨fun ω ↦ ⟨-ω.deg0, -ω.deg10, -ω.deg01, -ω.deg11⟩⟩
instance instSub : Sub (PolygonForm n) :=
  ⟨fun ω η ↦ ⟨ω.deg0 - η.deg0, ω.deg10 - η.deg10, ω.deg01 - η.deg01, ω.deg11 - η.deg11⟩⟩
instance instSMulComplex : SMul ℂ (PolygonForm n) :=
  ⟨fun c ω ↦ ⟨c • ω.deg0, c • ω.deg10, c • ω.deg01, c • ω.deg11⟩⟩
instance instSMulNat : SMul ℕ (PolygonForm n) :=
  ⟨fun k ω ↦ ⟨k • ω.deg0, k • ω.deg10, k • ω.deg01, k • ω.deg11⟩⟩
instance instSMulInt : SMul ℤ (PolygonForm n) :=
  ⟨fun k ω ↦ ⟨k • ω.deg0, k • ω.deg10, k • ω.deg01, k • ω.deg11⟩⟩

@[simp] theorem zero_deg0 : (0 : PolygonForm n).deg0 = 0 := rfl
@[simp] theorem zero_deg10 : (0 : PolygonForm n).deg10 = 0 := rfl
@[simp] theorem zero_deg01 : (0 : PolygonForm n).deg01 = 0 := rfl
@[simp] theorem zero_deg11 : (0 : PolygonForm n).deg11 = 0 := rfl

@[simp] theorem add_deg0 (ω η : PolygonForm n) : (ω + η).deg0 = ω.deg0 + η.deg0 := rfl
@[simp] theorem add_deg10 (ω η : PolygonForm n) : (ω + η).deg10 = ω.deg10 + η.deg10 := rfl
@[simp] theorem add_deg01 (ω η : PolygonForm n) : (ω + η).deg01 = ω.deg01 + η.deg01 := rfl
@[simp] theorem add_deg11 (ω η : PolygonForm n) : (ω + η).deg11 = ω.deg11 + η.deg11 := rfl

@[simp] theorem neg_deg0 (ω : PolygonForm n) : (-ω).deg0 = -ω.deg0 := rfl
@[simp] theorem neg_deg10 (ω : PolygonForm n) : (-ω).deg10 = -ω.deg10 := rfl
@[simp] theorem neg_deg01 (ω : PolygonForm n) : (-ω).deg01 = -ω.deg01 := rfl
@[simp] theorem neg_deg11 (ω : PolygonForm n) : (-ω).deg11 = -ω.deg11 := rfl

@[simp] theorem sub_deg0 (ω η : PolygonForm n) : (ω - η).deg0 = ω.deg0 - η.deg0 := rfl
@[simp] theorem sub_deg10 (ω η : PolygonForm n) : (ω - η).deg10 = ω.deg10 - η.deg10 := rfl
@[simp] theorem sub_deg01 (ω η : PolygonForm n) : (ω - η).deg01 = ω.deg01 - η.deg01 := rfl
@[simp] theorem sub_deg11 (ω η : PolygonForm n) : (ω - η).deg11 = ω.deg11 - η.deg11 := rfl

@[simp] theorem smul_deg0 (c : ℂ) (ω : PolygonForm n) : (c • ω).deg0 = c • ω.deg0 := rfl
@[simp] theorem smul_deg10 (c : ℂ) (ω : PolygonForm n) : (c • ω).deg10 = c • ω.deg10 := rfl
@[simp] theorem smul_deg01 (c : ℂ) (ω : PolygonForm n) : (c • ω).deg01 = c • ω.deg01 := rfl
@[simp] theorem smul_deg11 (c : ℂ) (ω : PolygonForm n) : (c • ω).deg11 = c • ω.deg11 := rfl

@[simp] theorem nsmul_deg0 (k : ℕ) (ω : PolygonForm n) : (k • ω).deg0 = k • ω.deg0 := rfl
@[simp] theorem nsmul_deg10 (k : ℕ) (ω : PolygonForm n) : (k • ω).deg10 = k • ω.deg10 := rfl
@[simp] theorem nsmul_deg01 (k : ℕ) (ω : PolygonForm n) : (k • ω).deg01 = k • ω.deg01 := rfl
@[simp] theorem nsmul_deg11 (k : ℕ) (ω : PolygonForm n) : (k • ω).deg11 = k • ω.deg11 := rfl

@[simp] theorem zsmul_deg0 (k : ℤ) (ω : PolygonForm n) : (k • ω).deg0 = k • ω.deg0 := rfl
@[simp] theorem zsmul_deg10 (k : ℤ) (ω : PolygonForm n) : (k • ω).deg10 = k • ω.deg10 := rfl
@[simp] theorem zsmul_deg01 (k : ℤ) (ω : PolygonForm n) : (k • ω).deg01 = k • ω.deg01 := rfl
@[simp] theorem zsmul_deg11 (k : ℤ) (ω : PolygonForm n) : (k • ω).deg11 = k • ω.deg11 := rfl

instance instAddCommGroup : AddCommGroup (PolygonForm n) where
  add_assoc a b c := by ext μ <;> simp [add_assoc]
  zero_add a := by ext μ <;> simp
  add_zero a := by ext μ <;> simp
  nsmul k a := k • a
  nsmul_zero a := by ext μ <;> simp
  nsmul_succ k a := by ext μ <;> simp <;> ring
  zsmul k a := k • a
  zsmul_zero' a := by ext μ <;> simp
  zsmul_succ' k a := by ext μ <;> simp [add_smul, one_smul]
  zsmul_neg' k a := by ext μ <;> simp [Int.negSucc_eq, add_smul, one_smul]
  neg_add_cancel a := by ext μ <;> simp
  add_comm a b := by ext μ <;> simp [add_comm]
  sub_eq_add_neg a b := by ext μ <;> simp [sub_eq_add_neg]

instance instModuleComplex : Module ℂ (PolygonForm n) where
  one_smul a := by ext μ <;> simp
  mul_smul c d a := by ext μ <;> simp [mul_assoc]
  smul_zero c := by ext μ <;> simp
  smul_add c a b := by ext μ <;> simp [mul_add]
  add_smul c d a := by ext μ <;> simp [add_mul]
  zero_smul a := by ext μ <;> simp

instance instOne : One (PolygonForm n) := ⟨⟨1, 0, 0, 0⟩⟩

instance instMul : Mul (PolygonForm n) where
  mul ω η :=
    { deg0 := fun μ ↦ ω.deg0 μ * η.deg0 μ
      deg10 := fun μ ↦ ω.deg0 μ * η.deg10 μ + ω.deg10 μ * η.deg0 (μ + 1)
      deg01 := fun μ ↦ ω.deg0 (μ + 1) * η.deg01 μ + ω.deg01 μ * η.deg0 μ
      deg11 := fun μ ↦ ω.deg0 μ * η.deg11 μ + ω.deg11 μ * η.deg0 μ +
        ω.deg01 (μ - 1) * η.deg10 (μ - 1) - ω.deg10 μ * η.deg01 μ }

@[simp] theorem one_deg0 : (1 : PolygonForm n).deg0 = 1 := rfl
@[simp] theorem one_deg10 : (1 : PolygonForm n).deg10 = 0 := rfl
@[simp] theorem one_deg01 : (1 : PolygonForm n).deg01 = 0 := rfl
@[simp] theorem one_deg11 : (1 : PolygonForm n).deg11 = 0 := rfl

@[simp] theorem mul_deg0 (ω η : PolygonForm n) (μ : ZMod n) :
    (ω * η).deg0 μ = ω.deg0 μ * η.deg0 μ := rfl
@[simp] theorem mul_deg10 (ω η : PolygonForm n) (μ : ZMod n) :
    (ω * η).deg10 μ = ω.deg0 μ * η.deg10 μ + ω.deg10 μ * η.deg0 (μ + 1) := rfl
@[simp] theorem mul_deg01 (ω η : PolygonForm n) (μ : ZMod n) :
    (ω * η).deg01 μ = ω.deg0 (μ + 1) * η.deg01 μ + ω.deg01 μ * η.deg0 μ := rfl
@[simp] theorem mul_deg11 (ω η : PolygonForm n) (μ : ZMod n) :
    (ω * η).deg11 μ = ω.deg0 μ * η.deg11 μ + ω.deg11 μ * η.deg0 μ +
      ω.deg01 (μ - 1) * η.deg10 (μ - 1) - ω.deg10 μ * η.deg01 μ := rfl

instance instRing : Ring (PolygonForm n) where
  mul_assoc a b c := by ext μ <;> simp <;> ring
  one_mul a := by ext μ <;> simp
  mul_one a := by ext μ <;> simp
  left_distrib a b c := by ext μ <;> simp <;> ring
  right_distrib a b c := by ext μ <;> simp <;> ring
  zero_mul a := by ext μ <;> simp
  mul_zero a := by ext μ <;> simp
  natCast k := ⟨fun _ ↦ k, 0, 0, 0⟩
  natCast_zero := by ext μ <;> simp
  natCast_succ k := by ext μ <;> simp
  intCast k := ⟨fun _ ↦ k, 0, 0, 0⟩
  intCast_ofNat k := rfl
  intCast_negSucc k := by
    ext μ
    · change ((Int.negSucc k : ℤ) : ℂ) = -(((k + 1 : ℕ) : ℂ))
      push_cast; ring
    · simp; rfl
    · simp; rfl
    · simp; rfl

instance instAlgebraComplex : Algebra ℂ (PolygonForm n) where
  algebraMap :=
    { toFun := fun c ↦ ⟨fun _ ↦ c, 0, 0, 0⟩
      map_one' := by ext μ <;> simp
      map_mul' := fun c d ↦ by ext μ <;> simp
      map_zero' := by ext μ <;> simp
      map_add' := fun c d ↦ by ext μ <;> simp }
  commutes' c ω := by ext μ <;> simp [mul_comm]
  smul_def' c ω := by ext μ <;> simp

/-- Degree-zero inclusion `C(V) →ₐ[ℂ] PolygonForm n`. -/
def iota (n : ℕ) : (ZMod n → ℂ) →ₐ[ℂ] PolygonForm n where
  toFun f := ⟨f, 0, 0, 0⟩
  map_one' := rfl
  map_mul' f g := by ext μ <;> simp
  map_zero' := rfl
  map_add' f g := by ext μ <;> simp
  commutes' c := rfl

@[simp] theorem iota_deg0 (f : ZMod n → ℂ) : (iota n f).deg0 = f := rfl
@[simp] theorem iota_deg10 (f : ZMod n → ℂ) : (iota n f).deg10 = 0 := rfl
@[simp] theorem iota_deg01 (f : ZMod n → ℂ) : (iota n f).deg01 = 0 := rfl
@[simp] theorem iota_deg11 (f : ZMod n → ℂ) : (iota n f).deg11 = 0 := rfl

instance instModuleLeft : Module (ZMod n → ℂ) (PolygonForm n) where
  smul f ω := iota n f * ω
  one_smul ω := by change iota n 1 * ω = ω; rw [map_one, one_mul]
  mul_smul f g ω := by
    change iota n (f * g) * ω = iota n f * (iota n g * ω)
    rw [map_mul, mul_assoc]
  smul_zero f := mul_zero _
  smul_add f ω η := mul_add _ _ _
  add_smul f g ω := by
    change iota n (f + g) * ω = iota n f * ω + iota n g * ω
    rw [map_add, add_mul]
  zero_smul ω := by change iota n 0 * ω = 0; rw [map_zero, zero_mul]

instance instModuleRight : Module (ZMod n → ℂ)ᵐᵒᵖ (PolygonForm n) where
  smul f ω := ω * iota n f.unop
  one_smul ω := by change ω * iota n 1 = ω; rw [map_one, mul_one]
  mul_smul f g ω := by
    change ω * iota n (g.unop * f.unop) = (ω * iota n g.unop) * iota n f.unop
    rw [map_mul, mul_assoc]
  smul_zero f := zero_mul _
  smul_add f ω η := add_mul _ _ _
  add_smul f g ω := by
    change ω * iota n (f.unop + g.unop) = ω * iota n f.unop + ω * iota n g.unop
    rw [map_add, mul_add]
  zero_smul ω := by change ω * iota n 0 = 0; rw [map_zero, mul_zero]

@[simp] theorem smul_left_def (f : ZMod n → ℂ) (ω : PolygonForm n) :
    f • ω = iota n f * ω := rfl
@[simp] theorem smul_right_def (f : ZMod n → ℂ) (ω : PolygonForm n) :
    op f • ω = ω * iota n f := rfl

instance instIsScalarTowerLeft : IsScalarTower ℂ (ZMod n → ℂ) (PolygonForm n) :=
  ⟨fun c f ω ↦ by ext μ <;> simp⟩

instance instIsScalarTowerRight : IsScalarTower ℂ (ZMod n → ℂ)ᵐᵒᵖ (PolygonForm n) :=
  ⟨fun c f ω ↦ by
    change ω * iota n (c • f).unop = c • (ω * iota n f.unop)
    ext μ <;> simp [MulOpposite.unop_smul]⟩

instance instSMulCommClassLeft : SMulCommClass (ZMod n → ℂ) ℂ (PolygonForm n) :=
  ⟨fun f c ω ↦ by ext μ <;> simp⟩

instance instSMulCommClassRight : SMulCommClass (ZMod n → ℂ)ᵐᵒᵖ ℂ (PolygonForm n) :=
  ⟨fun f c ω ↦ by
    change (c • ω) * iota n f.unop = c • (ω * iota n f.unop)
    ext μ <;> simp⟩

instance instSMulCommClassBimodule : SMulCommClass (ZMod n → ℂ) (ZMod n → ℂ)ᵐᵒᵖ (PolygonForm n) :=
  ⟨fun f g ω ↦ by
    change iota n f * (ω * iota n g.unop) = (iota n f * ω) * iota n g.unop
    rw [mul_assoc]⟩

end PolygonForm

section Calculus

/-- The internal `ℕ`-grading of `PolygonForm n`. -/
def polygonGrading (n : ℕ) : ℕ → Submodule ℂ (PolygonForm n)
  | 0 =>
    { carrier := {ω | ω.deg10 = 0 ∧ ω.deg01 = 0 ∧ ω.deg11 = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
      smul_mem' := fun c {a} ha ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2] }
  | 1 =>
    { carrier := {ω | ω.deg0 = 0 ∧ ω.deg11 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2, hb.1, hb.2]
      smul_mem' := fun c {a} ha ↦ by
        refine ⟨?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2] }
  | 2 =>
    { carrier := {ω | ω.deg0 = 0 ∧ ω.deg10 = 0 ∧ ω.deg01 = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
      smul_mem' := fun c {a} ha ↦ by
        refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2] }
  | _ + 3 => ⊥

@[simp] theorem mem_polygonGrading_zero {n : ℕ} {ω : PolygonForm n} :
    ω ∈ polygonGrading n 0 ↔ ω.deg10 = 0 ∧ ω.deg01 = 0 ∧ ω.deg11 = 0 := Iff.rfl
@[simp] theorem mem_polygonGrading_one {n : ℕ} {ω : PolygonForm n} :
    ω ∈ polygonGrading n 1 ↔ ω.deg0 = 0 ∧ ω.deg11 = 0 := Iff.rfl
@[simp] theorem mem_polygonGrading_two {n : ℕ} {ω : PolygonForm n} :
    ω ∈ polygonGrading n 2 ↔ ω.deg0 = 0 ∧ ω.deg10 = 0 ∧ ω.deg01 = 0 := Iff.rfl
@[simp] theorem polygonGrading_of_gt_two {n k : ℕ} (hk : 2 < k) :
    polygonGrading n k = ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  rfl

/-- Direct-sum decomposition map `PolygonForm n →ₗ[ℂ] ⨁ k, polygonGrading n k`. -/
def polygonDecompose (n : ℕ) :
    PolygonForm n →ₗ[ℂ] ⨁ k, polygonGrading n k where
  toFun ω :=
    DirectSum.lof ℂ ℕ (fun k ↦ polygonGrading n k) 0 ⟨⟨ω.deg0, 0, 0, 0⟩, rfl, rfl, rfl⟩ +
    DirectSum.lof ℂ ℕ (fun k ↦ polygonGrading n k) 1 ⟨⟨0, ω.deg10, ω.deg01, 0⟩, rfl, rfl⟩ +
    DirectSum.lof ℂ ℕ (fun k ↦ polygonGrading n k) 2 ⟨⟨0, 0, 0, ω.deg11⟩, rfl, rfl, rfl⟩
  map_add' ω η := by
    simp only [PolygonForm.add_deg0, PolygonForm.add_deg10, PolygonForm.add_deg01,
      PolygonForm.add_deg11]
    have h0 : (⟨⟨ω.deg0 + η.deg0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : polygonGrading n 0) =
        ⟨⟨ω.deg0, 0, 0, 0⟩, rfl, rfl, rfl⟩ + ⟨⟨η.deg0, 0, 0, 0⟩, rfl, rfl, rfl⟩ := by
      ext μ <;> simp
    have h1 : (⟨⟨0, ω.deg10 + η.deg10, ω.deg01 + η.deg01, 0⟩, rfl, rfl⟩ :
          polygonGrading n 1) =
        ⟨⟨0, ω.deg10, ω.deg01, 0⟩, rfl, rfl⟩ + ⟨⟨0, η.deg10, η.deg01, 0⟩, rfl, rfl⟩ := by
      ext μ <;> simp
    have h2 : (⟨⟨0, 0, 0, ω.deg11 + η.deg11⟩, rfl, rfl, rfl⟩ : polygonGrading n 2) =
        ⟨⟨0, 0, 0, ω.deg11⟩, rfl, rfl, rfl⟩ + ⟨⟨0, 0, 0, η.deg11⟩, rfl, rfl, rfl⟩ := by
      ext μ <;> simp
    rw [h0, h1, h2, map_add, map_add, map_add]
    abel
  map_smul' c ω := by
    simp only [RingHom.id_apply, PolygonForm.smul_deg0, PolygonForm.smul_deg10,
      PolygonForm.smul_deg01, PolygonForm.smul_deg11]
    have h0 : (⟨⟨c • ω.deg0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : polygonGrading n 0) =
        c • ⟨⟨ω.deg0, 0, 0, 0⟩, rfl, rfl, rfl⟩ := by
      ext μ <;> simp
    have h1 : (⟨⟨0, c • ω.deg10, c • ω.deg01, 0⟩, rfl, rfl⟩ : polygonGrading n 1) =
        c • ⟨⟨0, ω.deg10, ω.deg01, 0⟩, rfl, rfl⟩ := by
      ext μ <;> simp
    have h2 : (⟨⟨0, 0, 0, c • ω.deg11⟩, rfl, rfl, rfl⟩ : polygonGrading n 2) =
        c • ⟨⟨0, 0, 0, ω.deg11⟩, rfl, rfl, rfl⟩ := by
      ext μ <;> simp
    rw [h0, h1, h2, map_smul, map_smul, map_smul, smul_add, smul_add]

instance instPolygonGradedAlgebra (n : ℕ) : GradedAlgebra (polygonGrading n) where
  one_mem := ⟨rfl, rfl, rfl⟩
  mul_mem {i j a b} ha hb := by
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j
    · rw [mem_polygonGrading_zero] at ha hb ⊢
      refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
    · rw [mem_polygonGrading_zero] at ha; rw [mem_polygonGrading_one] at hb ⊢
      refine ⟨?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2]
    · rw [mem_polygonGrading_zero] at ha; rw [mem_polygonGrading_two] at hb ⊢
      refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, hb.1, hb.2.1, hb.2.2]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < j + 3), Submodule.mem_bot] at hb
      simp [hb]
    · rw [mem_polygonGrading_one] at ha; rw [mem_polygonGrading_zero] at hb
      change a * b ∈ polygonGrading n 1
      rw [mem_polygonGrading_one]
      refine ⟨?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2, hb.1, hb.2.1, hb.2.2]
    · rw [mem_polygonGrading_one] at ha hb
      change a * b ∈ polygonGrading n 2
      rw [mem_polygonGrading_two]
      refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, hb.1]
    · rw [mem_polygonGrading_one] at ha; rw [mem_polygonGrading_two] at hb
      have hab0 : a * b = 0 := by
        ext μ <;> simp [ha.1, ha.2, hb.1, hb.2.1, hb.2.2]
      rw [hab0]; exact zero_mem _
    · simp only [polygonGrading_of_gt_two (by omega : 2 < j + 3), Submodule.mem_bot] at hb
      simp [hb]
    · rw [mem_polygonGrading_two] at ha; rw [mem_polygonGrading_zero] at hb
      change a * b ∈ polygonGrading n 2
      rw [mem_polygonGrading_two]
      refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1]
    · rw [mem_polygonGrading_two] at ha; rw [mem_polygonGrading_one] at hb
      have hab0 : a * b = 0 := by
        ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2]
      rw [hab0]; exact zero_mem _
    · rw [mem_polygonGrading_two] at ha hb
      have hab0 : a * b = 0 := by
        ext μ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
      rw [hab0]; exact zero_mem _
    · simp only [polygonGrading_of_gt_two (by omega : 2 < j + 3), Submodule.mem_bot] at hb
      simp [hb]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < i + 3), Submodule.mem_bot] at ha
      simp [ha]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < i + 3), Submodule.mem_bot] at ha
      simp [ha]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < i + 3), Submodule.mem_bot] at ha
      simp [ha]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < i + 3), Submodule.mem_bot] at ha
      simp [ha]
  decompose' ω := polygonDecompose n ω
  left_inv ω := by
    change DirectSum.coeLinearMap (polygonGrading n) (polygonDecompose n ω) = ω
    ext μ <;> simp [polygonDecompose]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | @of k x =>
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      rcases k with _ | _ | _ | k
      · obtain ⟨ω, h10, h01, h11⟩ := x
        simp only [polygonDecompose, LinearMap.coe_mk, AddHom.coe_mk, h10, h01, h11,
          DirectSum.lof_eq_of]
        have h1 : (⟨⟨0, 0, 0, 0⟩, rfl, rfl⟩ : polygonGrading n 1) = 0 := rfl
        have h2 : (⟨⟨0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : polygonGrading n 2) = 0 := rfl
        rw [h1, h2, map_zero, map_zero, add_zero, add_zero]
        congr 1
        ext μ <;> simp [h10, h01, h11]
      · obtain ⟨ω, h0, h11⟩ := x
        simp only [polygonDecompose, LinearMap.coe_mk, AddHom.coe_mk, h0, h11, DirectSum.lof_eq_of]
        have h0' : (⟨⟨0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : polygonGrading n 0) = 0 := rfl
        have h2 : (⟨⟨0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : polygonGrading n 2) = 0 := rfl
        rw [h0', h2, map_zero, map_zero, zero_add, add_zero]
        congr 1
        ext μ <;> simp [h0, h11]
      · obtain ⟨ω, h0, h10, h01⟩ := x
        simp only [polygonDecompose, LinearMap.coe_mk, AddHom.coe_mk, h0, h10, h01,
          DirectSum.lof_eq_of]
        have h0' : (⟨⟨0, 0, 0, 0⟩, rfl, rfl, rfl⟩ : polygonGrading n 0) = 0 := rfl
        have h1 : (⟨⟨0, 0, 0, 0⟩, rfl, rfl⟩ : polygonGrading n 1) = 0 := rfl
        rw [h0', h1, map_zero, map_zero, add_zero, zero_add]
        congr 1
        ext μ <;> simp [h0, h10, h01]
      · have hx : x = 0 := Subtype.ext ((Submodule.mem_bot _).mp x.2)
        subst hx
        simp
    | add x y hx hy =>
      dsimp only at hx hy ⊢
      rw [map_add, map_add, hx, hy]

/-- The exterior differential `d` on `PolygonForm n`. -/
def polygonD (n : ℕ) : PolygonForm n →ₗ[ℂ] PolygonForm n where
  toFun ω :=
    { deg0 := 0
      deg10 := fun μ ↦ ω.deg0 (μ + 1) - ω.deg0 μ
      deg01 := fun μ ↦ ω.deg0 μ - ω.deg0 (μ + 1)
      deg11 := fun μ ↦ (ω.deg10 (μ - 1) + ω.deg01 (μ - 1)) - (ω.deg10 μ + ω.deg01 μ) }
  map_add' ω η := by ext μ <;> simp <;> ring
  map_smul' c ω := by ext μ <;> simp <;> ring

@[simp] theorem polygonD_deg0 (n : ℕ) (ω : PolygonForm n) : (polygonD n ω).deg0 = 0 := rfl
@[simp] theorem polygonD_deg10 (n : ℕ) (ω : PolygonForm n) (μ : ZMod n) :
    (polygonD n ω).deg10 μ = ω.deg0 (μ + 1) - ω.deg0 μ := rfl
@[simp] theorem polygonD_deg01 (n : ℕ) (ω : PolygonForm n) (μ : ZMod n) :
    (polygonD n ω).deg01 μ = ω.deg0 μ - ω.deg0 (μ + 1) := rfl
@[simp] theorem polygonD_deg11 (n : ℕ) (ω : PolygonForm n) (μ : ZMod n) :
    (polygonD n ω).deg11 μ =
      (ω.deg10 (μ - 1) + ω.deg01 (μ - 1)) - (ω.deg10 μ + ω.deg01 μ) := rfl

/-- The conjugate-linear graded `*`-involution on `PolygonForm n`. -/
def polygonStar (n : ℕ) : PolygonForm n →ₗ⋆[ℂ] PolygonForm n where
  toFun ω := ⟨star ω.deg0, -star ω.deg01, -star ω.deg10, -star ω.deg11⟩
  map_add' ω η := by ext μ <;> simp [add_comm]
  map_smul' c ω := by ext μ <;> simp [star_smul]

@[simp] theorem polygonStar_deg0 (n : ℕ) (ω : PolygonForm n) :
    (polygonStar n ω).deg0 = star ω.deg0 := rfl
@[simp] theorem polygonStar_deg10 (n : ℕ) (ω : PolygonForm n) :
    (polygonStar n ω).deg10 = -star ω.deg01 := rfl
@[simp] theorem polygonStar_deg01 (n : ℕ) (ω : PolygonForm n) :
    (polygonStar n ω).deg01 = -star ω.deg10 := rfl
@[simp] theorem polygonStar_deg11 (n : ℕ) (ω : PolygonForm n) :
    (polygonStar n ω).deg11 = -star ω.deg11 := rfl

/-- The `*`-differential calculus on `PolygonForm n` over `C(V) = (ZMod n → ℂ)`. -/
def polygonCalculus (n : ℕ) : StarDifferentialCalculus (ZMod n → ℂ) (PolygonForm n) where
  grading := polygonGrading n
  gradedAlgebra := instPolygonGradedAlgebra n
  ι := PolygonForm.iota n
  ι_mem_zero f := ⟨rfl, rfl, rfl⟩
  surjective_ι_zero ω hω := by
    rw [mem_polygonGrading_zero] at hω
    refine ⟨ω.deg0, ?_⟩
    ext μ <;> simp [hω.1, hω.2.1, hω.2.2]
  injective_ι f g h := congrArg PolygonForm.deg0 h
  smul_left_eq_mul f ω := rfl
  smul_right_eq_mul f ω := rfl
  d := polygonD n
  d_mem {k ω} hω := by
    rcases k with _ | _ | _ | k
    · rw [mem_polygonGrading_zero] at hω; rw [mem_polygonGrading_one]
      refine ⟨rfl, ?_⟩; ext μ; simp [hω.1, hω.2.1]
    · rw [mem_polygonGrading_one] at hω; rw [mem_polygonGrading_two]
      exact ⟨rfl, funext fun μ ↦ by simp [hω.1], funext fun μ ↦ by simp [hω.1]⟩
    · rw [mem_polygonGrading_two] at hω
      have hd0 : polygonD n ω = 0 := by ext μ <;> simp [hω.1, hω.2.1, hω.2.2]
      rw [hd0]; exact zero_mem _
    · simp only [polygonGrading_of_gt_two (by omega : 2 < k + 3), Submodule.mem_bot] at hω
      rw [hω, map_zero]; exact zero_mem _
  d_sq ω := by ext μ <;> simp
  leibniz {p ω} hω η := by
    rcases p with _ | _ | _ | p
    · rw [mem_polygonGrading_zero] at hω
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2] <;> ring
    · rw [mem_polygonGrading_one] at hω
      ext μ <;> simp [hω.1, hω.2]; ring
    · rw [mem_polygonGrading_two] at hω
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < p + 3), Submodule.mem_bot] at hω
      rw [hω]; simp
  starForm := polygonStar n
  starForm_involutive ω := by ext μ <;> simp
  starForm_mem {k ω} hω := by
    rcases k with _ | _ | _ | k
    · rw [mem_polygonGrading_zero] at hω ⊢
      refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [hω.1, hω.2.1, hω.2.2]
    · rw [mem_polygonGrading_one] at hω ⊢
      refine ⟨?_, ?_⟩ <;> ext μ <;> simp [hω.1, hω.2]
    · rw [mem_polygonGrading_two] at hω ⊢
      refine ⟨?_, ?_, ?_⟩ <;> ext μ <;> simp [hω.1, hω.2.1, hω.2.2]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < k + 3), Submodule.mem_bot] at hω
      rw [hω, map_zero]; exact zero_mem _
  starForm_ι f := by ext μ <;> simp
  starForm_mul {p q ω η} hω hη := by
    rcases p with _ | _ | _ | p <;> rcases q with _ | _ | _ | q
    · rw [mem_polygonGrading_zero] at hω hη
      ext μ
      · simp [mul_comm]
      · simp [hω.2.1, hη.2.1]
      · simp [hω.1, hη.1]
      · simp [hω.1, hω.2.1, hω.2.2, hη.2.2]
    · rw [mem_polygonGrading_zero] at hω; rw [mem_polygonGrading_one] at hη
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2, hη.1, hη.2, mul_comm]
    · rw [mem_polygonGrading_zero] at hω; rw [mem_polygonGrading_two] at hη
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2, hη.1, hη.2.1, hη.2.2, mul_comm]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < q + 3), Submodule.mem_bot] at hη
      simp [hη]
    · rw [mem_polygonGrading_one] at hω; rw [mem_polygonGrading_zero] at hη
      ext μ <;> simp [hω.1, hω.2, hη.1, hη.2.1, hη.2.2, mul_comm]
    · rw [mem_polygonGrading_one] at hω hη
      ext μ
      · simp [hω.1, hη.1]
      · simp [hω.1, hη.1]
      · simp [hω.1, hη.1]
      · simp [hω.1, hω.2, hη.1, hη.2]; ring
    · rw [mem_polygonGrading_one] at hω; rw [mem_polygonGrading_two] at hη
      ext μ <;> simp [hω.1, hω.2, hη.1, hη.2.1, hη.2.2]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < q + 3), Submodule.mem_bot] at hη
      simp [hη]
    · rw [mem_polygonGrading_two] at hω; rw [mem_polygonGrading_zero] at hη
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2, hη.1, hη.2.1, hη.2.2, mul_comm]
    · rw [mem_polygonGrading_two] at hω; rw [mem_polygonGrading_one] at hη
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2, hη.1, hη.2]
    · rw [mem_polygonGrading_two] at hω hη
      ext μ <;> simp [hω.1, hω.2.1, hω.2.2, hη.1, hη.2.1, hη.2.2]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < q + 3), Submodule.mem_bot] at hη
      simp [hη]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < p + 3), Submodule.mem_bot] at hω
      simp [hω]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < p + 3), Submodule.mem_bot] at hω
      simp [hω]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < p + 3), Submodule.mem_bot] at hω
      simp [hω]
    · simp only [polygonGrading_of_gt_two (by omega : 2 < p + 3), Submodule.mem_bot] at hω
      simp [hω]
  d_starForm ω := by
    ext μ
    · simp
    · simp
    · simp
    · simp; ring

/-- The almost complex operator `J` on `PolygonForm n`. -/
def polygonJ (n : ℕ) : PolygonForm n →ₗ[ℂ] PolygonForm n where
  toFun ω := ⟨0, Complex.I • ω.deg10, (-Complex.I) • ω.deg01, 0⟩
  map_add' ω η := by ext μ <;> simp <;> ring
  map_smul' c ω := by ext μ <;> simp [mul_left_comm]

@[simp] theorem polygonJ_deg0 (n : ℕ) (ω : PolygonForm n) : (polygonJ n ω).deg0 = 0 := rfl
@[simp] theorem polygonJ_deg10 (n : ℕ) (ω : PolygonForm n) (μ : ZMod n) :
    (polygonJ n ω).deg10 μ = Complex.I * ω.deg10 μ := rfl
@[simp] theorem polygonJ_deg01 (n : ℕ) (ω : PolygonForm n) (μ : ZMod n) :
    (polygonJ n ω).deg01 μ = -Complex.I * ω.deg01 μ := rfl
@[simp] theorem polygonJ_deg11 (n : ℕ) (ω : PolygonForm n) : (polygonJ n ω).deg11 = 0 := rfl

/-- The almost complex structure on `polygonCalculus n`. -/
def polygonAlmostComplex (n : ℕ) : AlmostComplexStructure (polygonCalculus n) where
  J := polygonJ n
  J_mem {k ω} hω := by
    rcases k with _ | _ | _ | k
    · rw [polygonCalculus] at hω ⊢; dsimp only at hω ⊢
      rw [mem_polygonGrading_zero] at hω ⊢
      refine ⟨?_, ?_, rfl⟩ <;> ext μ <;> simp [hω.1, hω.2.1]
    · rw [polygonCalculus] at hω ⊢; dsimp only at hω ⊢
      rw [mem_polygonGrading_one] at hω ⊢
      exact ⟨rfl, rfl⟩
    · rw [polygonCalculus] at hω ⊢; dsimp only at hω ⊢
      rw [mem_polygonGrading_two] at hω ⊢
      refine ⟨rfl, ?_, ?_⟩ <;> ext μ <;> simp [hω.2.1, hω.2.2]
    · change ω ∈ polygonGrading n (k + 3) at hω
      rw [polygonGrading_of_gt_two (by omega), Submodule.mem_bot] at hω
      rw [hω, map_zero]; exact zero_mem _
  J_mul ω η := by ext μ <;> simp <;> ring
  J_ι f := by ext μ <;> simp [polygonCalculus]
  J_sq_one {ω} hω := by
    change ω ∈ polygonGrading n 1 at hω
    rw [mem_polygonGrading_one] at hω
    ext μ <;> simp [hω.1, hω.2, ← mul_assoc]
  J_starForm ω := by ext μ <;> simp [polygonCalculus, polygonStar, Complex.conj_I]
  bidegree_decomp k ω hω := by
    rcases k with _ | _ | _ | k
    · change ω ∈ polygonGrading n 0 at hω
      refine Submodule.mem_iSup_of_mem 0
        (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega))
        ⟨hω, Module.End.mem_eigenspace_iff.mpr ?_⟩)
      rw [mem_polygonGrading_zero] at hω
      ext μ <;> simp [hω.1, hω.2.1]
    · change ω ∈ polygonGrading n 1 at hω
      rw [mem_polygonGrading_one] at hω
      let ω10 : PolygonForm n := ⟨0, ω.deg10, 0, 0⟩
      let ω01 : PolygonForm n := ⟨0, 0, ω.deg01, 0⟩
      have hsum : ω = ω10 + ω01 := by ext μ <;> simp [ω10, ω01, hω.1, hω.2]
      have h10 : ω10 ∈ (polygonCalculus n).grading 1 ⊓
          Module.End.eigenspace (polygonJ n : Module.End ℂ (PolygonForm n))
            (Complex.I * ((1 : ℕ) - ((1 - 1 : ℕ) : ℂ))) := by
        refine ⟨show ω10 ∈ polygonGrading n 1 from ⟨rfl, rfl⟩,
          Module.End.mem_eigenspace_iff.mpr ?_⟩
        ext μ <;> simp [ω10]
      have h01 : ω01 ∈ (polygonCalculus n).grading 1 ⊓
          Module.End.eigenspace (polygonJ n : Module.End ℂ (PolygonForm n))
            (Complex.I * ((0 : ℕ) - ((1 - 0 : ℕ) : ℂ))) := by
        refine ⟨show ω01 ∈ polygonGrading n 1 from ⟨rfl, rfl⟩,
          Module.End.mem_eigenspace_iff.mpr ?_⟩
        ext μ <;> simp [ω01]
      rw [hsum]
      exact Submodule.add_mem _
        (Submodule.mem_iSup_of_mem 1
          (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega)) h10))
        (Submodule.mem_iSup_of_mem 0
          (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega)) h01))
    · change ω ∈ polygonGrading n 2 at hω
      refine Submodule.mem_iSup_of_mem 1
        (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (by omega))
        ⟨hω, Module.End.mem_eigenspace_iff.mpr ?_⟩)
      rw [mem_polygonGrading_two] at hω
      ext μ <;> simp [hω.2.1, hω.2.2]
    · change ω ∈ polygonGrading n (k + 3) at hω
      rw [polygonGrading_of_gt_two (by omega), Submodule.mem_bot] at hω
      rw [hω]; exact zero_mem _

theorem mem_polygon_formBidegree_10_iff (n : ℕ) {ω : PolygonForm n} :
    ω ∈ (polygonAlmostComplex n).formBidegree 1 0 ↔
      ω.deg0 = 0 ∧ ω.deg01 = 0 ∧ ω.deg11 = 0 := by
  rw [AlmostComplexStructure.mem_formBidegree_iff]
  constructor
  · rintro ⟨h1, hJ⟩
    change ω ∈ polygonGrading n 1 at h1
    rw [mem_polygonGrading_one] at h1
    refine ⟨h1.1, ?_, h1.2⟩
    ext μ
    have h := congrFun (congrArg PolygonForm.deg01 hJ) μ
    simp only [polygonAlmostComplex, polygonJ_deg01, Nat.cast_one, Nat.cast_zero, sub_zero,
      mul_one, PolygonForm.smul_deg01, Pi.smul_apply, smul_eq_mul] at h
    have h2 : (2 * Complex.I) * ω.deg01 μ = 0 := by
      calc (2 * Complex.I) * ω.deg01 μ = Complex.I * ω.deg01 μ - (-Complex.I * ω.deg01 μ) := by ring
        _ = 0 := by rw [← h, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rintro ⟨h0, h01, h11⟩
    refine ⟨show ω ∈ polygonGrading n 1 from ⟨h0, h11⟩, ?_⟩
    ext μ <;> simp [polygonAlmostComplex, h0, h01, h11]

theorem mem_polygon_formBidegree_01_iff (n : ℕ) {ω : PolygonForm n} :
    ω ∈ (polygonAlmostComplex n).formBidegree 0 1 ↔
      ω.deg0 = 0 ∧ ω.deg10 = 0 ∧ ω.deg11 = 0 := by
  rw [AlmostComplexStructure.mem_formBidegree_iff]
  constructor
  · rintro ⟨h1, hJ⟩
    change ω ∈ polygonGrading n 1 at h1
    rw [mem_polygonGrading_one] at h1
    refine ⟨h1.1, ?_, h1.2⟩
    ext μ
    have h := congrFun (congrArg PolygonForm.deg10 hJ) μ
    simp only [polygonAlmostComplex, polygonJ_deg10, Nat.cast_zero, Nat.cast_one, zero_sub,
      mul_neg, mul_one, PolygonForm.smul_deg10, Pi.smul_apply, smul_eq_mul] at h
    have h2 : (2 * Complex.I) * ω.deg10 μ = 0 := by
      calc (2 * Complex.I) * ω.deg10 μ = Complex.I * ω.deg10 μ - (-Complex.I * ω.deg10 μ) := by ring
        _ = 0 := by rw [h, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · rintro ⟨h0, h10, h11⟩
    refine ⟨show ω ∈ polygonGrading n 1 from ⟨h0, h11⟩, ?_⟩
    ext μ <;> simp [polygonAlmostComplex, h0, h10, h11]

theorem mem_polygon_formBidegree_11_iff (n : ℕ) {ω : PolygonForm n} :
    ω ∈ (polygonAlmostComplex n).formBidegree 1 1 ↔
      ω.deg0 = 0 ∧ ω.deg10 = 0 ∧ ω.deg01 = 0 := by
  rw [AlmostComplexStructure.mem_formBidegree_iff]
  constructor
  · rintro ⟨h2, _⟩
    exact (mem_polygonGrading_two).mp h2
  · rintro ⟨h0, h10, h01⟩
    refine ⟨show ω ∈ polygonGrading n 2 from ⟨h0, h10, h01⟩, ?_⟩
    ext μ <;> simp [polygonAlmostComplex, h10, h01]

theorem polygon_formBidegree_20_eq_bot (n : ℕ) :
    (polygonAlmostComplex n).formBidegree 2 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  rw [AlmostComplexStructure.mem_formBidegree_iff] at hω
  have hω1 : ω ∈ polygonGrading n 2 := hω.1
  have h02 := (mem_polygonGrading_two).mp hω1
  ext μ
  · exact congrFun h02.1 μ
  · exact congrFun h02.2.1 μ
  · exact congrFun h02.2.2 μ
  · have hμ := congrFun (congrArg PolygonForm.deg11 hω.2) μ
    simp only [polygonAlmostComplex, polygonJ_deg11, Nat.cast_ofNat, Nat.cast_zero, sub_zero,
      PolygonForm.smul_deg11, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hμ
    exact (mul_eq_zero.mp hμ.symm).resolve_left (mul_ne_zero Complex.I_ne_zero two_ne_zero)

theorem polygon_formBidegree_02_eq_bot (n : ℕ) :
    (polygonAlmostComplex n).formBidegree 0 2 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ω hω
  rw [AlmostComplexStructure.mem_formBidegree_iff] at hω
  have hω1 : ω ∈ polygonGrading n 2 := hω.1
  have h02 := (mem_polygonGrading_two).mp hω1
  ext μ
  · exact congrFun h02.1 μ
  · exact congrFun h02.2.1 μ
  · exact congrFun h02.2.2 μ
  · have hμ := congrFun (congrArg PolygonForm.deg11 hω.2) μ
    simp only [polygonAlmostComplex, polygonJ_deg11, Nat.cast_zero, Nat.cast_ofNat, zero_sub,
      mul_neg, PolygonForm.smul_deg11, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hμ
    have hneg : (Complex.I * 2) * ω.deg11 μ = 0 := by
      calc (Complex.I * 2) * ω.deg11 μ = -(-(Complex.I * 2) * ω.deg11 μ) := by ring
        _ = -0 := by rw [← hμ]
        _ = 0 := neg_zero
    exact (mul_eq_zero.mp hneg).resolve_left (mul_ne_zero Complex.I_ne_zero two_ne_zero)

/-- Integrability of `polygonAlmostComplex n`: since `Ω^{2,0} = Ω^{0,2} = ⊥`, `d(Ω^1) ⊆ Ω^{1,1}`. -/
theorem isIntegrable_polygonAlmostComplex (n : ℕ) :
    (polygonAlmostComplex n).IsIntegrable := by
  refine ⟨fun {ω} hω ↦ ?_, fun {ω} hω ↦ ?_⟩
  · have h01 : ω.deg0 = 0 := ((mem_polygon_formBidegree_10_iff n).mp hω).1
    exact Submodule.mem_sup_right ((mem_polygon_formBidegree_11_iff n).mpr
      ⟨by ext μ; simp [polygonCalculus], by ext μ; simp [polygonCalculus, h01],
       by ext μ; simp [polygonCalculus, h01]⟩)
  · have h01 : ω.deg0 = 0 := ((mem_polygon_formBidegree_01_iff n).mp hω).1
    exact Submodule.mem_sup_left ((mem_polygon_formBidegree_11_iff n).mpr
      ⟨by ext μ; simp [polygonCalculus], by ext μ; simp [polygonCalculus, h01],
       by ext μ; simp [polygonCalculus, h01]⟩)

end Calculus

section BasisAndGraph

/-- Vertex indicator `δ_μ : ZMod n → ℂ`. -/
def vertexDelta (n : ℕ) (μ : ZMod n) : ZMod n → ℂ :=
  Pi.single μ 1

/-- Degree-`(1, 0)` basis form `ξ_{μ → μ + 1}`. -/
def xiFwd {n : ℕ} (μ : ZMod n) : PolygonForm n :=
  ⟨0, Pi.single μ 1, 0, 0⟩

/-- Degree-`(0, 1)` basis form `ξ_{μ + 1 → μ}`. -/
def xiBwd {n : ℕ} (μ : ZMod n) : PolygonForm n :=
  ⟨0, 0, Pi.single μ 1, 0⟩

/-- Degree-`(1, 1)` basis form `ξ_{μ → μ - 1} ∧ ξ_{μ - 1 → μ}`. -/
def polygonVol {n : ℕ} (μ : ZMod n) : PolygonForm n :=
  ⟨0, 0, 0, Pi.single μ 1⟩

/-- Adjacency predicate of the bidirected `n`-gon on `ZMod n`. -/
def polygonAdj (n : ℕ) (μ ν : ZMod n) : Prop :=
  ν = μ + 1 ∨ μ = ν + 1

/-- For `n ≥ 3`, forward and backward polygon neighbors `μ + 1` and `μ - 1` are distinct from `μ`
and from each other, so the bidirected `n`-gon has no self-loops or collapsed `2`-cycles. -/
theorem zmod_polygon_distinct {n : ℕ} (hn : 3 ≤ n) (μ : ZMod n) :
    μ + 1 ≠ μ ∧ μ - 1 ≠ μ ∧ μ + 1 ≠ μ - 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    exact one_ne_zero hv
  have h2 : (2 : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
    exact absurd hv (by decide)
  refine ⟨fun h ↦ h1 (by linear_combination h), fun h ↦ h1 (by linear_combination -h),
    fun h ↦ h2 (by linear_combination h)⟩

section BasisIdentities
variable {n : ℕ}

theorem xiFwd_mem_10 (μ : ZMod n) : xiFwd μ ∈ (polygonAlmostComplex n).formBidegree 1 0 :=
  (mem_polygon_formBidegree_10_iff n).mpr ⟨rfl, rfl, rfl⟩

theorem xiBwd_mem_01 (μ : ZMod n) : xiBwd μ ∈ (polygonAlmostComplex n).formBidegree 0 1 :=
  (mem_polygon_formBidegree_01_iff n).mpr ⟨rfl, rfl, rfl⟩

theorem polygonVol_mem_11 (μ : ZMod n) :
    polygonVol μ ∈ (polygonAlmostComplex n).formBidegree 1 1 :=
  (mem_polygon_formBidegree_11_iff n).mpr ⟨rfl, rfl, rfl⟩

@[simp] theorem star_xiFwd (μ : ZMod n) : polygonStar n (xiFwd μ) = -xiBwd μ := by
  ext ν <;> simp [xiFwd, xiBwd]

@[simp] theorem star_xiBwd (μ : ZMod n) : polygonStar n (xiBwd μ) = -xiFwd μ := by
  ext ν <;> simp [xiFwd, xiBwd]

@[simp] theorem star_polygonVol (μ : ZMod n) : polygonStar n (polygonVol μ) = -polygonVol μ := by
  ext ν <;> simp [polygonVol]

@[simp] theorem xiFwd_mul_xiBwd (μ : ZMod n) : xiFwd μ * xiBwd μ = -polygonVol μ := by
  ext ν
  · simp [xiFwd, xiBwd, polygonVol]
  · simp [xiFwd, xiBwd, polygonVol]
  · simp [xiFwd, xiBwd, polygonVol]
  · simp [xiFwd, xiBwd, polygonVol, Pi.single_apply]

@[simp] theorem xiBwd_mul_xiFwd (μ : ZMod n) : xiBwd μ * xiFwd μ = polygonVol (μ + 1) := by
  ext ν
  · simp [xiFwd, xiBwd, polygonVol]
  · simp [xiFwd, xiBwd, polygonVol]
  · simp [xiFwd, xiBwd, polygonVol]
  · simp only [PolygonForm.mul_deg11, xiBwd, xiFwd, polygonVol, Pi.single_apply]
    by_cases h : ν - 1 = μ
    · have h' : ν = μ + 1 := eq_add_of_sub_eq h
      simp [h']
    · have h' : ν ≠ μ + 1 := fun h'' ↦ h (sub_eq_of_eq_add h'')
      simp [h, h']

/-- Wedge product `ξ_{μ → μ-1} ∧ ξ_{μ-1 → μ} = polygonVol μ`. -/
theorem xiBwd_sub_one_mul_xiFwd_sub_one (μ : ZMod n) :
    xiBwd (μ - 1) * xiFwd (μ - 1) = polygonVol μ := by
  rw [xiBwd_mul_xiFwd, sub_add_cancel]

theorem xiBwd_deg0 (n : ℕ) (μ : ZMod n) : (xiBwd μ : PolygonForm n).deg0 = 0 := rfl

theorem xiBwd_deg10 (n : ℕ) (μ : ZMod n) : (xiBwd μ : PolygonForm n).deg10 = 0 := rfl

theorem xiBwd_deg01 (n : ℕ) (μ ν : ZMod n) :
    (xiBwd μ : PolygonForm n).deg01 ν = if ν = μ then 1 else 0 := by
  change (Pi.single μ (1 : ℂ) : ZMod n → ℂ) ν = _
  simp [Pi.single_apply]

theorem xiBwd_deg11 (n : ℕ) (μ : ZMod n) : (xiBwd μ : PolygonForm n).deg11 = 0 := rfl

end BasisIdentities

end BasisAndGraph

section KahlerAndHodgeStar

/-- The canonical Kähler form `κ = i ∑_μ ξ_{μ → μ-1} ∧ ξ_{μ-1 → μ}` on `PolygonForm n`. -/
def polygonKappa (n : ℕ) : PolygonForm n := ⟨0, 0, 0, fun _ ↦ Complex.I⟩

theorem polygonKappa_eq_sum (n : ℕ) [NeZero n] :
    polygonKappa n = Complex.I • ∑ μ : ZMod n, polygonVol μ := by
  have hdeg0 : (∑ μ : ZMod n, polygonVol μ).deg0 = 0 := by
    induction (Finset.univ : Finset (ZMod n)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PolygonForm.add_deg0, ih]
      exact add_zero _
  have hdeg10 : (∑ μ : ZMod n, polygonVol μ).deg10 = 0 := by
    induction (Finset.univ : Finset (ZMod n)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PolygonForm.add_deg10, ih]
      exact add_zero _
  have hdeg01 : (∑ μ : ZMod n, polygonVol μ).deg01 = 0 := by
    induction (Finset.univ : Finset (ZMod n)) using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, PolygonForm.add_deg01, ih]
      exact add_zero _
  have hdeg11 : ∀ ν : ZMod n, (∑ μ : ZMod n, polygonVol μ).deg11 ν = 1 := fun ν ↦ by
    have hmap : ∀ s : Finset (ZMod n),
        (∑ μ ∈ s, polygonVol μ).deg11 ν = ∑ μ ∈ s, (polygonVol μ).deg11 ν := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
          PolygonForm.add_deg11, Pi.add_apply, ih]
    rw [hmap Finset.univ]
    simp [polygonVol, Pi.single_apply]
  ext ν <;> simp [polygonKappa, hdeg0, hdeg10, hdeg01, hdeg11]

/-- `\label{Kahler form}`: `κ = i ∑_μ ξ_{μ → μ-1} ∧ ξ_{μ-1 → μ}` is a Kähler form of complex
dimension `1` on `PolygonForm n`. -/
def polygonKahler (n : ℕ) : KahlerStructure (polygonAlmostComplex n) 1 where
  grading_eq_bot_of_gt {k} hk := by
    change polygonGrading n k = ⊥
    exact polygonGrading_of_gt_two (by omega)
  kappa := polygonKappa n
  kappa_mem := (mem_polygon_formBidegree_11_iff n).mpr ⟨rfl, rfl, rfl⟩
  d_kappa := by ext μ <;> simp [polygonCalculus, polygonKappa]
  kappa_comm ω := by ext μ <;> simp [polygonKappa, mul_comm]
  starForm_kappa := by ext μ <;> simp [polygonCalculus, polygonKappa]
  hard_lefschetz {k} hk := by
    obtain rfl : k = 0 := by omega
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · apply Subtype.ext
      have h0 : x.1 ∈ polygonGrading n 0 := x.2
      have hy0 : y.1 ∈ polygonGrading n 0 := y.2
      rw [mem_polygonGrading_zero] at h0 hy0
      have h11 : ∀ μ : ZMod n, Complex.I * x.1.deg0 μ = Complex.I * y.1.deg0 μ := fun μ ↦ by
        have := congrFun (congrArg PolygonForm.deg11 (congrArg Subtype.val hxy)) μ
        simpa [polygonKappa] using this
      ext μ
      · exact mul_left_cancel₀ Complex.I_ne_zero (h11 μ)
      · exact congrFun (h0.1.trans hy0.1.symm) μ
      · exact congrFun (h0.2.1.trans hy0.2.1.symm) μ
      · exact congrFun (h0.2.2.trans hy0.2.2.symm) μ
    · have hy2 : y.1 ∈ polygonGrading n 2 := y.2
      rw [mem_polygonGrading_two] at hy2
      refine ⟨⟨⟨fun μ ↦ (-Complex.I) * y.1.deg11 μ, 0, 0, 0⟩, rfl, rfl, rfl⟩, Subtype.ext ?_⟩
      ext μ <;> simp [polygonKappa, hy2.1, hy2.2.1, hy2.2.2, ← mul_assoc, Complex.I_mul_I]

/-- `\label{Hodgestarformula}`: primitive `0`-forms equal `Ω^0`. -/
theorem polygon_primitiveForms_zero (n : ℕ) :
    (polygonKahler n).primitiveForms 0 = (polygonCalculus n).grading 0 := by
  ext ω
  rw [(polygonKahler n).mem_primitiveForms_iff (by omega : 0 ≤ 1), and_iff_left_iff_imp]
  intro hω
  change ω ∈ polygonGrading n 0 at hω
  rw [mem_polygonGrading_zero] at hω
  simp only [Nat.sub_zero, pow_succ, mul_apply_eq_comp, KahlerStructure.lefschetz_apply,
    polygonKahler]
  ext μ <;> simp [polygonKappa, hω.1, hω.2.1, hω.2.2]

/-- `\label{Hodgestarformula}`: primitive `(1, 0)`-forms equal `Ω^{1,0}`. -/
theorem polygon_primitiveBidegree_10 (n : ℕ) :
    (polygonKahler n).primitiveBidegree 1 0 = (polygonAlmostComplex n).formBidegree 1 0 := by
  ext ω
  rw [KahlerStructure.primitiveBidegree_def, Submodule.mem_inf,
    (polygonKahler n).mem_primitiveForms_iff (by omega : 1 + 0 ≤ 1),
    and_iff_right_iff_imp]
  intro hω
  rw [mem_polygon_formBidegree_10_iff] at hω
  refine ⟨⟨hω.1, hω.2.2⟩, ?_⟩
  simp only [Nat.add_zero, Nat.sub_self, zero_add, pow_one, KahlerStructure.lefschetz_apply,
    polygonKahler]
  ext μ <;> simp [polygonKappa, hω.1, hω.2.1, hω.2.2]

/-- `\label{Hodgestarformula}`: primitive `(0, 1)`-forms equal `Ω^{0,1}`. -/
theorem polygon_primitiveBidegree_01 (n : ℕ) :
    (polygonKahler n).primitiveBidegree 0 1 = (polygonAlmostComplex n).formBidegree 0 1 := by
  ext ω
  rw [KahlerStructure.primitiveBidegree_def, Submodule.mem_inf,
    (polygonKahler n).mem_primitiveForms_iff (by omega : 0 + 1 ≤ 1),
    and_iff_right_iff_imp]
  intro hω
  rw [mem_polygon_formBidegree_01_iff] at hω
  refine ⟨⟨hω.1, hω.2.2⟩, ?_⟩
  simp only [Nat.sub_self, zero_add, pow_one, KahlerStructure.lefschetz_apply,
    polygonKahler]
  ext μ <;> simp [polygonKappa, hω.1, hω.2.1, hω.2.2]

/-- `\label{Hodgestarformula}`: primitive `2`-forms vanish. -/
theorem polygon_primitiveForms_two (n : ℕ) :
    (polygonKahler n).primitiveForms 2 = ⊥ :=
  (polygonKahler n).primitiveForms_eq_bot_of_gt (by omega)

/-- `\label{Hodgestarformula}`: `*_κ(f) = f κ` on `0`-forms. -/
theorem polygon_hodgeStar_deg0 (n : ℕ) (f : ZMod n → ℂ) :
    (polygonKahler n).dimOneHodgeStar.hodgeStar ((polygonCalculus n).ι f) =
      f • polygonKappa n := by
  rw [(polygonKahler n).dimOneHodgeStar_ι, (polygonCalculus n).smul_left_eq_mul]
  change (polygonCalculus n).ι f * polygonKappa n = (polygonCalculus n).ι f * polygonKappa n
  rfl

/-- `\label{Hodgestarformula}`: `*_κ(ω) = -i ω` for `ω ∈ Ω^{1,0}`. -/
theorem polygon_hodgeStar_10 (n : ℕ) {ω : PolygonForm n}
    (hω : ω ∈ (polygonAlmostComplex n).formBidegree 1 0) :
    (polygonKahler n).dimOneHodgeStar.hodgeStar ω = (-Complex.I) • ω :=
  (polygonKahler n).dimOneHodgeStar_of_mem_10 hω

/-- `\label{Hodgestarformula}`: `*_κ(ω) = i ω` for `ω ∈ Ω^{0,1}`. -/
theorem polygon_hodgeStar_01 (n : ℕ) {ω : PolygonForm n}
    (hω : ω ∈ (polygonAlmostComplex n).formBidegree 0 1) :
    (polygonKahler n).dimOneHodgeStar.hodgeStar ω = Complex.I • ω :=
  (polygonKahler n).dimOneHodgeStar_of_mem_01 hω

/-- `\label{Hodgestarformula}`: `*_κ(f κ) = f` on `2`-forms. -/
theorem polygon_hodgeStar_deg2 (n : ℕ) (f : ZMod n → ℂ) :
    (polygonKahler n).dimOneHodgeStar.hodgeStar (f • polygonKappa n) =
      (polygonCalculus n).ι f :=
  (polygonKahler n).dimOneHodgeStar_smul_kappa f

/-- `\label{Hodgestarformula}`: `*_κ(ω) = f` for any `2`-form `ω` with `L_κ(f) = ω`. -/
theorem polygon_hodgeStar_of_lefschetz (n : ℕ) {f : ZMod n → ℂ} {ω : PolygonForm n}
    (hω : (polygonKahler n).lefschetz ((polygonCalculus n).ι f) = ω) :
    (polygonKahler n).dimOneHodgeStar.hodgeStar ω = (polygonCalculus n).ι f :=
  (polygonKahler n).dimOneHodgeStar_of_lefschetz hω

/-- Explicit coordinate formula for `g_κ(ω, η)` on `PolygonForm n`. -/
theorem polygon_kahlerMetric_apply (n : ℕ) (ω η : PolygonForm n) (μ : ZMod n) :
    (polygonKahler n).dimOneHodgeStar.kahlerMetric ω η μ =
      ω.deg0 μ * star (η.deg0 μ) + ω.deg10 μ * star (η.deg10 μ) +
        ω.deg01 (μ - 1) * star (η.deg01 (μ - 1)) + ω.deg11 μ * star (η.deg11 μ) := by
  set S := (polygonKahler n).dimOneHodgeStar
  let ω0 : PolygonForm n := ⟨ω.deg0, 0, 0, 0⟩
  let ω1 : PolygonForm n := ⟨0, ω.deg10, ω.deg01, 0⟩
  let ω2 : PolygonForm n := ⟨0, 0, 0, ω.deg11⟩
  let η0 : PolygonForm n := ⟨η.deg0, 0, 0, 0⟩
  let η1 : PolygonForm n := ⟨0, η.deg10, η.deg01, 0⟩
  let η2 : PolygonForm n := ⟨0, 0, 0, η.deg11⟩
  have hω : ω = ω0 + ω1 + ω2 := by ext ν <;> simp [ω0, ω1, ω2]
  have hη : η = η0 + η1 + η2 := by ext ν <;> simp [η0, η1, η2]
  have hω0 : ω0 ∈ (polygonCalculus n).grading 0 := ⟨rfl, rfl, rfl⟩
  have hω1 : ω1 ∈ (polygonCalculus n).grading 1 := ⟨rfl, rfl⟩
  have hω2 : ω2 ∈ (polygonCalculus n).grading 2 := ⟨rfl, rfl, rfl⟩
  have hη0 : η0 ∈ (polygonCalculus n).grading 0 := ⟨rfl, rfl, rfl⟩
  have hη1 : η1 ∈ (polygonCalculus n).grading 1 := ⟨rfl, rfl⟩
  have hη2 : η2 ∈ (polygonCalculus n).grading 2 := ⟨rfl, rfl, rfl⟩
  have hm0 : S.kahlerMetric ω0 η0 = fun ν ↦ ω.deg0 ν * star (η.deg0 ν) := by
    rw [S.kahlerMetric_of_mem hω0 hη0]
    have hstar : (polygonCalculus n).starForm η0 = (polygonCalculus n).ι (star η.deg0) := by
      ext ν <;> simp [η0, polygonCalculus]
    rw [hstar, (polygonKahler n).dimOneHodgeStar_ι]
    have hprod : ω0 * (star η.deg0 • (polygonKahler n).kappa) =
        (fun ν ↦ ω.deg0 ν * star (η.deg0 ν)) • (polygonKahler n).kappa := by
      ext ν <;> simp [ω0, polygonKahler, polygonKappa]; ring
    rw [hprod]
    change (polygonCalculus n).projZero (S.hodgeStar ((fun ν ↦ ω.deg0 ν * star (η.deg0 ν)) •
      (polygonKahler n).kappa)) = _
    rw [(polygonKahler n).dimOneHodgeStar_smul_kappa, (polygonCalculus n).projZero_ι]
  have hm1 : S.kahlerMetric ω1 η1 =
      fun ν ↦ ω.deg10 ν * star (η.deg10 ν) + ω.deg01 (ν - 1) * star (η.deg01 (ν - 1)) := by
    rw [S.kahlerMetric_of_mem hω1 hη1]
    let η10 : PolygonForm n := ⟨0, η.deg10, 0, 0⟩
    let η01 : PolygonForm n := ⟨0, 0, η.deg01, 0⟩
    have hη1_split : η1 = η10 + η01 := by ext ν <;> simp [η1, η10, η01]
    have hstar10 : (polygonCalculus n).starForm η10 ∈
        (polygonAlmostComplex n).formBidegree 0 1 := by
      rw [mem_polygon_formBidegree_01_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ext ν <;> simp [η10, polygonCalculus]
    have hstar01 : (polygonCalculus n).starForm η01 ∈
        (polygonAlmostComplex n).formBidegree 1 0 := by
      rw [mem_polygon_formBidegree_10_iff]
      refine ⟨?_, ?_, ?_⟩ <;> ext ν <;> simp [η01, polygonCalculus]
    have hs_η1 : S.hodgeStar ((polygonCalculus n).starForm η1) =
        ⟨0, Complex.I • star η.deg01, (-Complex.I) • star η.deg10, 0⟩ := by
      rw [hη1_split, map_add, map_add,
        (polygonKahler n).dimOneHodgeStar_of_mem_01 hstar10,
        (polygonKahler n).dimOneHodgeStar_of_mem_10 hstar01]
      ext ν <;> simp [η10, η01, polygonCalculus]
    have hprod : ω1 * S.hodgeStar ((polygonCalculus n).starForm η1) =
        (fun ν ↦ ω.deg10 ν * star (η.deg10 ν) + ω.deg01 (ν - 1) * star (η.deg01 (ν - 1))) •
          polygonKappa n := by
      rw [hs_η1]
      ext ν
      · simp [ω1, polygonKappa]
      · simp [ω1, polygonKappa]
      · simp [ω1, polygonKappa]
      · simp [ω1, polygonKappa]; ring
    rw [hprod]
    change (polygonCalculus n).projZero (S.hodgeStar ((fun ν ↦ ω.deg10 ν * star (η.deg10 ν) +
      ω.deg01 (ν - 1) * star (η.deg01 (ν - 1))) • (polygonKahler n).kappa)) = _
    rw [(polygonKahler n).dimOneHodgeStar_smul_kappa, (polygonCalculus n).projZero_ι]
  have hm2 : S.kahlerMetric ω2 η2 = fun ν ↦ ω.deg11 ν * star (η.deg11 ν) := by
    rw [S.kahlerMetric_of_mem hω2 hη2]
    have hstar : (polygonCalculus n).starForm η2 =
        (fun ν ↦ Complex.I * star (η.deg11 ν)) • (polygonKahler n).kappa := by
      ext ν
      · simp [η2, polygonCalculus, polygonKahler, polygonKappa]
      · simp [η2, polygonCalculus, polygonKahler, polygonKappa]
      · simp [η2, polygonCalculus, polygonKahler, polygonKappa]
      · simp [η2, polygonCalculus, polygonKahler, polygonKappa]
        ring_nf; rw [Complex.I_sq]; ring
    rw [hstar, (polygonKahler n).dimOneHodgeStar_smul_kappa]
    have hprod : ω2 * (polygonCalculus n).ι (fun ν ↦ Complex.I * star (η.deg11 ν)) =
        (fun ν ↦ ω.deg11 ν * star (η.deg11 ν)) • (polygonKahler n).kappa := by
      ext ν
      · simp [ω2, polygonCalculus, polygonKahler, polygonKappa]
      · simp [ω2, polygonCalculus, polygonKahler, polygonKappa]
      · simp [ω2, polygonCalculus, polygonKahler, polygonKappa]
      · simp [ω2, polygonCalculus, polygonKahler, polygonKappa]; ring
    rw [hprod, (polygonKahler n).dimOneHodgeStar_smul_kappa, (polygonCalculus n).projZero_ι]
  conv_lhs => rw [hω, hη]
  simp only [S.kahlerMetric_add_left, S.kahlerMetric_add_right,
    S.kahlerMetric_of_mem_ne (by decide : 0 ≠ 1) hω0 hη1,
    S.kahlerMetric_of_mem_ne (by decide : 0 ≠ 2) hω0 hη2,
    S.kahlerMetric_of_mem_ne (by decide : 1 ≠ 0) hω1 hη0,
    S.kahlerMetric_of_mem_ne (by decide : 1 ≠ 2) hω1 hη2,
    S.kahlerMetric_of_mem_ne (by decide : 2 ≠ 0) hω2 hη0,
    S.kahlerMetric_of_mem_ne (by decide : 2 ≠ 1) hω2 hη1,
    hm0, hm1, hm2, add_zero, zero_add, Pi.add_apply]
  ring

/-- `\label{positivedefinite}`: the canonical Kähler Hermitian metric `g_κ` on `PolygonForm n`
is positive definite. -/
theorem polygon_kahlerMetric_isPositiveDefinite (n : ℕ) :
    (polygonKahler n).dimOneHodgeStar.IsPositiveDefinite := by
  refine ⟨fun ω ↦ ?_, fun ω hω ↦ ?_⟩
  · rw [mem_starPositiveCone_pi_complex_iff]
    intro μ
    rw [polygon_kahlerMetric_apply]
    have hnorm : ∀ z : ℂ, 0 ≤ (z * star z).re ∧ (z * star z).im = 0 := fun z ↦ by
      simp [Complex.mul_conj, Complex.normSq_nonneg]
    have h0 := hnorm (ω.deg0 μ)
    have h1 := hnorm (ω.deg10 μ)
    have h2 := hnorm (ω.deg01 (μ - 1))
    have h3 := hnorm (ω.deg11 μ)
    refine ⟨add_nonneg (add_nonneg (add_nonneg h0.1 h1.1) h2.1) h3.1, ?_⟩
    simp only [Complex.add_im, h0.2, h1.2, h2.2, h3.2, add_zero]
  · have hμ : ∀ μ : ZMod n,
        Complex.normSq (ω.deg0 μ) + Complex.normSq (ω.deg10 μ) +
          Complex.normSq (ω.deg01 (μ - 1)) + Complex.normSq (ω.deg11 μ) = 0 := fun μ ↦ by
      have := congrArg Complex.re (congrFun hω μ)
      rw [polygon_kahlerMetric_apply] at this
      simpa [Complex.mul_conj, Complex.normSq_apply] using this
    ext μ
    · exact Complex.normSq_eq_zero.mp (by
        have hns := hμ μ
        nlinarith [Complex.normSq_nonneg (ω.deg0 μ), Complex.normSq_nonneg (ω.deg10 μ),
          Complex.normSq_nonneg (ω.deg01 (μ - 1)), Complex.normSq_nonneg (ω.deg11 μ)])
    · exact Complex.normSq_eq_zero.mp (by
        have hns := hμ μ
        nlinarith [Complex.normSq_nonneg (ω.deg0 μ), Complex.normSq_nonneg (ω.deg10 μ),
          Complex.normSq_nonneg (ω.deg01 (μ - 1)), Complex.normSq_nonneg (ω.deg11 μ)])
    · exact Complex.normSq_eq_zero.mp (by
        have hns := hμ (μ + 1)
        rw [add_sub_cancel_right] at hns
        nlinarith [Complex.normSq_nonneg (ω.deg0 (μ + 1)), Complex.normSq_nonneg (ω.deg10 (μ + 1)),
          Complex.normSq_nonneg (ω.deg01 μ), Complex.normSq_nonneg (ω.deg11 (μ + 1))])
    · exact Complex.normSq_eq_zero.mp (by
        have hns := hμ μ
        nlinarith [Complex.normSq_nonneg (ω.deg0 μ), Complex.normSq_nonneg (ω.deg10 μ),
          Complex.normSq_nonneg (ω.deg01 (μ - 1)), Complex.normSq_nonneg (ω.deg11 μ)])

end KahlerAndHodgeStar

end

end Papers.arxiv_2407_11400
