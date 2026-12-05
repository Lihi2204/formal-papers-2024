module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Ana-Maria Radu,
   "Lagrangian extensions and left symmetric structures on the four-dimensional real Lie
   superalgebras", arXiv:2410.01520, https://arxiv.org/abs/2410.01520. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.LagrangianExtension
public import Papers.arxiv_2410_01520.QuasiFrobenius22
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: `T*`-Extensions of Four-Dimensional Real Lie Superalgebras

This module constructs all `T*`-extension realizations in Section 4 (Table `tab:TQF`) of
Bouarroudj–Radu (`arXiv:2410.01520`):
- `D^7_{p, -p}` (all `p : ℝ`, including `D^7_{1, -1}` even),
- `(D^7_{1/2, 1/2})^2`,
- `(D^7_{1-p, p})` (all `p : ℝ`),
- `(D^{10}_0)^1` (even form),
- `(D^{10}_0)^2` (even form, with repaired basis scaling `e₂ = -2 e₁*`),
- `(C^1_1 + A)` (nontrivial cyclic `2`-cocycle),
- `(C^3 + A)`.

Each family is realized on the canonical `(1|1)`-dimensional base superspace `Fin 2 → ℝ` with
explicit torsion-free flat connection, cyclic `2`-cocycle, and `IsStronglyPolarizedQFIso`
identifying the `2|2` Backhouse Lie superalgebra and its Table 1/2 orthosymplectic form with the
`T*`-extension. All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### `(1|1)`-dimensional base superspace infrastructure for `T*`-extensions -/

/-- Explicit two-coordinate vector constructor on `Fin 2 → ℝ`. -/
def vec2T (a b : ℝ) : Fin 2 → ℝ
  | 0 => a
  | 1 => b

@[simp] theorem vec2T_zero (a b : ℝ) : vec2T a b 0 = a := by rfl
@[simp] theorem vec2T_one (a b : ℝ) : vec2T a b 1 = b := by rfl

private theorem fin2T_cases (k : Fin 2) : k = 0 ∨ k = 1 := by
  fin_cases k <;> simp

private theorem koszulSign_zsmul_realT (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem zmod2T_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private theorem ks00T : ((koszulSign 0 0 : ℤ) : ℝ) = 1 := by simp
private theorem ks01T : ((koszulSign 0 1 : ℤ) : ℝ) = 1 := by simp
private theorem ks10T : ((koszulSign 1 0 : ℤ) : ℝ) = 1 := by simp
private theorem ks11T : ((koszulSign 1 1 : ℤ) : ℝ) = -1 := by simp

/-- Standard `(1|1)`-grading on `Fin 2 → ℝ` (`u₀` even, `u₁` odd) used as the base superspace
for all seven `T*`-extension families in Section 4. -/
def tStarBaseGrading (i : ZMod 2) : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {u : Fin 2 → ℝ | (i = 0 → u 1 = 0) ∧ (i = 1 → u 0 = 0)}
  add_mem' {u v} hu hv := ⟨fun h ↦ by simp [hu.1 h, hv.1 h], fun h ↦ by simp [hu.2 h, hv.2 h]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  smul_mem' r {u} hu := ⟨fun h ↦ by simp [hu.1 h], fun h ↦ by simp [hu.2 h]⟩

theorem mem_tStarBaseGrading_zero_iff {u : Fin 2 → ℝ} :
    u ∈ tStarBaseGrading 0 ↔ u 1 = 0 := by
  change ((0 : ZMod 2) = 0 → u 1 = 0) ∧ ((0 : ZMod 2) = 1 → u 0 = 0) ↔ u 1 = 0
  exact ⟨fun h ↦ h.1 rfl, fun h ↦ ⟨fun _ ↦ h, fun h01 ↦ absurd h01 (by decide)⟩⟩

theorem mem_tStarBaseGrading_one_iff {u : Fin 2 → ℝ} :
    u ∈ tStarBaseGrading 1 ↔ u 0 = 0 := by
  change ((1 : ZMod 2) = 0 → u 1 = 0) ∧ ((1 : ZMod 2) = 1 → u 0 = 0) ↔ u 0 = 0
  exact ⟨fun h ↦ h.2 rfl, fun h ↦ ⟨fun h10 ↦ absurd h10 (by decide), fun _ ↦ h⟩⟩

/-- Canonical `DirectSum.Decomposition` for `tStarBaseGrading`. -/
instance instDecompositionTStarBaseGrading : DirectSum.Decomposition tStarBaseGrading :=
  let p0 : (Fin 2 → ℝ) →ₗ[ℝ] ↥(tStarBaseGrading 0) :=
    { toFun := fun u ↦ ⟨vec2T (u 0) 0, mem_tStarBaseGrading_zero_iff.mpr (vec2T_one _ _)⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun k ↦ by
        simp only [Submodule.coe_add, Pi.add_apply]
        rcases fin2T_cases k with rfl | rfl <;> simp
      map_smul' := fun r u ↦ Subtype.ext <| funext fun k ↦ by
        change vec2T (r * u 0) 0 k = r * vec2T (u 0) 0 k
        rcases fin2T_cases k with rfl | rfl <;> simp }
  let p1 : (Fin 2 → ℝ) →ₗ[ℝ] ↥(tStarBaseGrading 1) :=
    { toFun := fun u ↦ ⟨vec2T 0 (u 1), mem_tStarBaseGrading_one_iff.mpr (vec2T_zero _ _)⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun k ↦
        (by rcases fin2T_cases k with rfl | rfl <;> simp :
          vec2T 0 (u 1 + v 1) k = vec2T 0 (u 1) k + vec2T 0 (v 1) k)
      map_smul' := fun r u ↦ Subtype.ext <| funext fun k ↦
        (by rcases fin2T_cases k with rfl | rfl <;> simp :
          vec2T 0 (r * u 1) k = r * vec2T 0 (u 1) k) }
  DirectSum.Decomposition.ofLinearMap tStarBaseGrading
    ((DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(tStarBaseGrading i)) 0).comp p0 +
      (DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(tStarBaseGrading i)) 1).comp p1)
    (LinearMap.ext fun u ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, p0, p1, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rcases fin2T_cases k with rfl | rfl <;> simp)
    (DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : (y : Fin 2 → ℝ) 1 = 0 := mem_tStarBaseGrading_zero_iff.mp y.2
        have h0 : p0 y.1 = y := Subtype.ext <| funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl
          · rfl
          · exact hy.symm
        have h1 : p1 y.1 = 0 := Subtype.ext <| funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl
          · rfl
          · exact hy
        rw [h0, h1, map_zero, add_zero]
      · have hy : (y : Fin 2 → ℝ) 0 = 0 := mem_tStarBaseGrading_one_iff.mp y.2
        have h0 : p0 y.1 = 0 := Subtype.ext <| funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl
          · exact hy
          · rfl
        have h1 : p1 y.1 = y := Subtype.ext <| funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl
          · exact hy.symm
          · rfl
        rw [h0, h1, map_zero, zero_add])

private theorem proj_tStarBase_zero (u : Fin 2 → ℝ) :
    proj tStarBaseGrading 0 u = vec2T (u 0) 0 := by
  have hsum : u = vec2T (u 0) 0 + vec2T 0 (u 1) := funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;> simp
  conv_lhs => rw [hsum, map_add]
  rw [proj_of_mem_same tStarBaseGrading (mem_tStarBaseGrading_zero_iff.mpr rfl),
    proj_of_mem_ne tStarBaseGrading (mem_tStarBaseGrading_one_iff.mpr rfl) (by decide), add_zero]

private theorem proj_tStarBase_one (u : Fin 2 → ℝ) :
    proj tStarBaseGrading 1 u = vec2T 0 (u 1) := by
  have hsum : u = vec2T (u 0) 0 + vec2T 0 (u 1) := funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;> simp
  conv_lhs => rw [hsum, map_add]
  rw [proj_of_mem_ne tStarBaseGrading (mem_tStarBaseGrading_zero_iff.mpr rfl) (by decide),
    proj_of_mem_same tStarBaseGrading (mem_tStarBaseGrading_one_iff.mpr rfl), zero_add]

private theorem parityInvolution_tStarBase (u : Fin 2 → ℝ) :
    parityInvolution tStarBaseGrading u = vec2T (u 0) (-u 1) := by
  rw [parityInvolution_apply, proj_tStarBase_zero, proj_tStarBase_one]
  funext k; rcases fin2T_cases k with rfl | rfl <;> simp

/-- Explicit dual functional `a • u₀* + b • u₁*` on `Fin 2 → ℝ`. -/
def dual2T (a b : ℝ) : Module.Dual ℝ (Fin 2 → ℝ) :=
  a • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
  b • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

@[simp] theorem dual2T_apply (a b : ℝ) (v : Fin 2 → ℝ) :
    dual2T a b v = a * v 0 + b * v 1 := by
  simp [dual2T]

private theorem dual_eq_dual2T (ξ : Module.Dual ℝ (Fin 2 → ℝ)) :
    ξ = dual2T (ξ (vec2T 1 0)) (ξ (vec2T 0 1)) := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = v 0 • vec2T 1 0 + v 1 • vec2T 0 1 := funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, dual2T_apply]; ring

private theorem dual2T_mem_dualGrading_zero_iff {a b : ℝ} :
    dual2T a b ∈ LieSuperalgebra.dualGrading tStarBaseGrading 0 ↔ b = 0 := by
  rw [LieSuperalgebra.mem_dualGrading_iff, LieSuperalgebra.isHomogeneousDual_iff]
  constructor
  · intro h
    simpa [dual2T_apply] using h 1 (vec2T 0 1) (mem_tStarBaseGrading_one_iff.mpr rfl) (by decide)
  · rintro rfl j v hv hj
    rcases eq_zero_or_eq_one j with rfl | rfl
    · exact absurd rfl hj
    · simp [dual2T_apply, mem_tStarBaseGrading_one_iff.mp hv]

private theorem dual2T_mem_dualGrading_one_iff {a b : ℝ} :
    dual2T a b ∈ LieSuperalgebra.dualGrading tStarBaseGrading 1 ↔ a = 0 := by
  rw [LieSuperalgebra.mem_dualGrading_iff, LieSuperalgebra.isHomogeneousDual_iff]
  constructor
  · intro h
    simpa [dual2T_apply] using h 0 (vec2T 1 0) (mem_tStarBaseGrading_zero_iff.mpr rfl) (by decide)
  · rintro rfl j v hv hj
    rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [dual2T_apply, mem_tStarBaseGrading_zero_iff.mp hv]
    · exact absurd rfl hj

private def lsa11TBracket (lam μ : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ vec2T (μ * u 1 * v 1) (lam * (u 0 * v 1 - u 1 * v 0)))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.add_apply, vec2T_zero, vec2T_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, vec2T_zero, vec2T_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.add_apply, vec2T_zero, vec2T_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, vec2T_zero, vec2T_one]; ring))

private theorem lsa11TBracket_apply (lam μ : ℝ) (u v : Fin 2 → ℝ) :
    lsa11TBracket lam μ u v = vec2T (μ * u 1 * v 1) (lam * (u 0 * v 1 - u 1 * v 0)) := by rfl

/-- General `(1|1)`-dimensional Lie superalgebra `ℋ` with `[u₀, u₁] = lam u₁` and `[u₁, u₁] = μ u₀`
(valid whenever `lam * μ = 0`). -/
@[instance_reducible]
def lsa11T (lam μ : ℝ) (h : lam * μ = 0) : LieSuperalgebra ℝ tStarBaseGrading where
  bracket := lsa11TBracket lam μ
  bracket_mem_grading := fun {i j u v} hu hv ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, mem_tStarBaseGrading_zero_iff, lsa11TBracket_apply, vec2T_one,
        mem_tStarBaseGrading_zero_iff.mp hu, mem_tStarBaseGrading_zero_iff.mp hv]; ring
    · rw [zero_add, mem_tStarBaseGrading_one_iff, lsa11TBracket_apply, vec2T_zero,
        mem_tStarBaseGrading_zero_iff.mp hu]; ring
    · rw [add_zero, mem_tStarBaseGrading_one_iff, lsa11TBracket_apply, vec2T_zero,
        mem_tStarBaseGrading_zero_iff.mp hv]; ring
    · rw [zmod2T_one_add_one, mem_tStarBaseGrading_zero_iff, lsa11TBracket_apply, vec2T_one,
        mem_tStarBaseGrading_one_iff.mp hu, mem_tStarBaseGrading_one_iff.mp hv]; ring
  bracket_skew := fun {i j u v} hu hv ↦ by
    funext k; rw [Pi.neg_apply, Pi.smul_apply, koszulSign_zsmul_realT]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks00T, hu1, hv1]; ring)
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks01T, hu1, hv0]; ring)
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks10T, hu0, hv1]; ring)
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks11T, hu0, hv0]; ring)
  bracket_jacobi := fun {i j u v} w hu hv ↦ by
    funext k; rw [Pi.add_apply, Pi.smul_apply, koszulSign_zsmul_realT]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks00T, hu1, hv1]; ring)
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks01T, hu1, hv0]
        calc _ = (lam * μ) * (u 0 * v 1 * w 1) * 0 := by ring
          _ = (lam * μ) * (u 0 * v 1 * w 1) * 2 := by rw [h]; ring
          _ = _ := by ring
      · simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks01T, hu1, hv0]; ring
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks10T, hu0, hv1]
        calc _ = (lam * μ) * (u 1 * v 0 * w 1) := by ring
          _ = (lam * μ) * (-(u 1 * v 0 * w 1)) := by rw [h]; ring
          _ = _ := by ring
      · simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks10T, hu0, hv1]; ring
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks11T, hu0, hv0]
        calc _ = -(lam * μ) * (u 1 * v 1 * w 0) := by ring
          _ = (lam * μ) * (u 1 * v 1 * w 0) := by rw [h]; ring
          _ = _ := by ring
      · simp only [lsa11TBracket_apply, vec2T_zero, vec2T_one, ks11T, hu0, hv0]
        calc _ = (lam * μ) * (-(u 1 * v 1 * w 1)) := by ring
          _ = (lam * μ) * (u 1 * v 1 * w 1 * 2) := by rw [h]; ring
          _ = _ := by ring

@[simp] theorem lsa11T_bracket_apply (lam μ : ℝ) (h : lam * μ = 0) (u v : Fin 2 → ℝ) :
    (lsa11T lam μ h).bracket u v = vec2T (μ * u 1 * v 1) (lam * (u 0 * v 1 - u 1 * v 0)) := by rfl

/-- General even connection on `(Fin 2 → ℝ, tStarBaseGrading)`:
`∇ u₀ u₀ = a u₀`, `∇ u₀ u₁ = b u₁`, `∇ u₁ u₀ = c u₁`, `∇ u₁ u₁ = d u₀`. -/
def conn11T (a b c d : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ vec2T (a * u 0 * v 0 + d * u 1 * v 1) (b * u 0 * v 1 + c * u 1 * v 0))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.add_apply, vec2T_zero, vec2T_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, vec2T_zero, vec2T_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.add_apply, vec2T_zero, vec2T_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, vec2T_zero, vec2T_one]; ring))

@[simp] theorem conn11T_apply (a b c d : ℝ) (u v : Fin 2 → ℝ) :
    conn11T a b c d u v = vec2T (a * u 0 * v 0 + d * u 1 * v 1) (b * u 0 * v 1 + c * u 1 * v 0) :=
  by rfl

private theorem isTorsionFreeFlat_conn11T {lam μ a b c d : ℝ} (h : lam * μ = 0)
    (ht1 : b - c = lam) (ht2 : 2 * d = μ)
    (hf1 : b * c - c * a = lam * c) (hf2 : a * d - d * b = lam * d)
    (hf3 : 2 * d * c = μ * a) (hf4 : 2 * c * d = μ * b) :
    let _ := lsa11T lam μ h
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading (conn11T a b c d) := by
  let _ := lsa11T lam μ h
  rw [LieSuperalgebra.isTorsionFreeFlat_iff, LieSuperalgebra.isConnection_iff,
    LieSuperalgebra.isTorsionFree_iff, LieSuperalgebra.isFlat_iff]
  refine ⟨fun i j u v hu hv ↦ ?_, fun i j u v hu hv ↦ ?_, fun i j u v w hu hv ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, mem_tStarBaseGrading_zero_iff]
      simp [mem_tStarBaseGrading_zero_iff.mp hu, mem_tStarBaseGrading_zero_iff.mp hv]
    · rw [zero_add, mem_tStarBaseGrading_one_iff]
      simp [mem_tStarBaseGrading_zero_iff.mp hu, mem_tStarBaseGrading_one_iff.mp hv]
    · rw [add_zero, mem_tStarBaseGrading_one_iff]
      simp [mem_tStarBaseGrading_one_iff.mp hu, mem_tStarBaseGrading_zero_iff.mp hv]
    · rw [zmod2T_one_add_one, mem_tStarBaseGrading_zero_iff]
      simp [mem_tStarBaseGrading_one_iff.mp hu, mem_tStarBaseGrading_one_iff.mp hv]
  · funext k; rw [Pi.sub_apply, Pi.smul_apply, koszulSign_zsmul_realT]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks00T, hu1, hv1]; ring)
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero,
          ks01T, hu1, hv0]; ring
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_one,
          ks01T, hu1, hv0]; rw [← ht1]; ring
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero,
          ks10T, hu0, hv1]; ring
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_one,
          ks10T, hu0, hv1]; rw [← ht1]; ring
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero,
          ks11T, hu0, hv0]; rw [← ht2]; ring
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_one,
          ks11T, hu0, hv0]; ring
  · funext k; rw [Pi.sub_apply, Pi.smul_apply, koszulSign_zsmul_realT]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl <;>
        (change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks00T, hu1, hv1]; ring)
    · have hu1 := mem_tStarBaseGrading_zero_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks01T, hu1, hv0]
        calc _ = (a * d - d * b) * (u 0 * v 1 * w 1) := by ring
          _ = (lam * d) * (u 0 * v 1 * w 1) := by rw [hf2]
          _ = _ := by ring
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks01T, hu1, hv0]
        calc _ = (b * c - c * a) * (u 0 * v 1 * w 0) := by ring
          _ = (lam * c) * (u 0 * v 1 * w 0) := by rw [hf1]
          _ = _ := by ring
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv1 := mem_tStarBaseGrading_zero_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks10T, hu0, hv1]
        calc _ = -(a * d - d * b) * (u 1 * v 0 * w 1) := by ring
          _ = -(lam * d) * (u 1 * v 0 * w 1) := by rw [hf2]
          _ = _ := by ring
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks10T, hu0, hv1]
        calc _ = -(b * c - c * a) * (u 1 * v 0 * w 0) := by ring
          _ = -(lam * c) * (u 1 * v 0 * w 0) := by rw [hf1]
          _ = _ := by ring
    · have hu0 := mem_tStarBaseGrading_one_iff.mp hu
      have hv0 := mem_tStarBaseGrading_one_iff.mp hv
      rcases fin2T_cases k with rfl | rfl
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks11T, hu0, hv0]
        calc _ = (2 * d * c) * (u 1 * v 1 * w 0) := by ring
          _ = (μ * a) * (u 1 * v 1 * w 0) := by rw [hf3]
          _ = _ := by ring
      · change _ = _; simp only [conn11T_apply, lsa11T_bracket_apply, vec2T_zero, vec2T_one,
          ks11T, hu0, hv0]
        calc _ = (2 * c * d) * (u 1 * v 1 * w 1) := by ring
          _ = (μ * b) * (u 1 * v 1 * w 1) := by rw [hf4]
          _ = _ := by ring

private theorem dualConnRep_conn11T_apply (a b c d : ℝ) (u : Fin 2 → ℝ) (p q : ℝ)
    (v : Fin 2 → ℝ) :
    LieSuperalgebra.dualConnRep tStarBaseGrading (conn11T a b c d) u (dual2T p q) v =
      (-a * p * u 0 + c * q * u 1) * v 0 + (-b * q * u 0 - d * p * u 1) * v 1 := by
  rw [LieSuperalgebra.dualConnRep_apply, LieSuperalgebra.parityInvolution_dualGrading_apply,
    proj_tStarBase_zero, proj_tStarBase_one, parityInvolution_tStarBase]
  simp only [conn11T_apply, dual2T_apply, vec2T_zero, vec2T_one]; ring

private theorem tStar11_bracket_apply {lam μ a b c d : ℝ} (h : lam * μ = 0)
    (α : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 2 → ℝ))
    (htf : let _ := lsa11T lam μ h; LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading
      (conn11T a b c d))
    (hcoc : let _ := lsa11T lam μ h; LieSuperalgebra.IsSuperTwoCocycle tStarBaseGrading
      (LieSuperalgebra.dualGrading tStarBaseGrading)
      (LieSuperalgebra.dualConnRep tStarBaseGrading (conn11T a b c d)) α)
    (u v : Fin 2 → ℝ) (p₁ q₁ p₂ q₂ : ℝ) :
    let _ := lsa11T lam μ h
    (LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading (conn11T a b c d) α
      htf.isConnection htf.isFlat hcoc).bracket (u, dual2T p₁ q₁) (v, dual2T p₂ q₂) =
      (vec2T (μ * u 1 * v 1) (lam * (u 0 * v 1 - u 1 * v 0)),
        dual2T
          ((-a * p₂ * u 0 + c * q₂ * u 1) - (-a * p₁ * v 0 - c * q₁ * v 1) +
            α u v (vec2T 1 0))
          ((-b * q₂ * u 0 - d * p₂ * u 1) - (-b * q₁ * v 0 - d * p₁ * v 1) +
            α u v (vec2T 0 1))) := by
  let _ := lsa11T lam μ h
  let T := LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading (conn11T a b c d) α
    htf.isConnection htf.isFlat hcoc
  let x₀ : (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) := (vec2T (u 0) 0, dual2T p₁ 0)
  let x₁ : (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) := (vec2T 0 (u 1), dual2T 0 q₁)
  let y₀ : (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) := (vec2T (v 0) 0, dual2T p₂ 0)
  let y₁ : (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) := (vec2T 0 (v 1), dual2T 0 q₂)
  have hx0 : x₀ ∈ LieSuperalgebra.tStarGrading tStarBaseGrading 0 :=
    LieSuperalgebra.mem_tStarGrading_iff.mpr
      ⟨mem_tStarBaseGrading_zero_iff.mpr rfl, dual2T_mem_dualGrading_zero_iff.mpr rfl⟩
  have hx1 : x₁ ∈ LieSuperalgebra.tStarGrading tStarBaseGrading 1 :=
    LieSuperalgebra.mem_tStarGrading_iff.mpr
      ⟨mem_tStarBaseGrading_one_iff.mpr rfl, dual2T_mem_dualGrading_one_iff.mpr rfl⟩
  have hy0 : y₀ ∈ LieSuperalgebra.tStarGrading tStarBaseGrading 0 :=
    LieSuperalgebra.mem_tStarGrading_iff.mpr
      ⟨mem_tStarBaseGrading_zero_iff.mpr rfl, dual2T_mem_dualGrading_zero_iff.mpr rfl⟩
  have hy1 : y₁ ∈ LieSuperalgebra.tStarGrading tStarBaseGrading 1 :=
    LieSuperalgebra.mem_tStarGrading_iff.mpr
      ⟨mem_tStarBaseGrading_one_iff.mpr rfl, dual2T_mem_dualGrading_one_iff.mpr rfl⟩
  have hx : (u, dual2T p₁ q₁) = x₀ + x₁ := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [x₀, x₁])
    (LinearMap.ext fun w ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, dual2T_apply, x₀, x₁]; ring)
  have hy : (v, dual2T p₂ q₂) = y₀ + y₁ := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [y₀, y₁])
    (LinearMap.ext fun w ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, dual2T_apply, y₀, y₁]; ring)
  have hu : u = vec2T (u 0) 0 + vec2T 0 (u 1) := funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;> simp
  have hv : v = vec2T (v 0) 0 + vec2T 0 (v 1) := funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;> simp
  change T.bracket (u, dual2T p₁ q₁) (v, dual2T p₂ q₂) = _
  rw [hx, hy]; simp only [map_add, LinearMap.add_apply]
  rw [LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx0 hy0,
    LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx0 hy1,
    LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx1 hy0,
    LieSuperalgebra.tStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx1 hy1]
  refine Prod.ext (funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;>
      (simp only [Prod.fst_add, Pi.add_apply, x₀, x₁, y₀, y₁, lsa11T_bracket_apply,
        vec2T_zero, vec2T_one]; ring)) (LinearMap.ext fun w ↦ ?_)
  have hw : w = w 0 • vec2T 1 0 + w 1 • vec2T 0 1 := funext fun k ↦ by
    rcases fin2T_cases k with rfl | rfl <;> simp
  have hα : α (vec2T (u 0) 0) (vec2T (v 0) 0) w + α (vec2T (u 0) 0) (vec2T 0 (v 1)) w +
      (α (vec2T 0 (u 1)) (vec2T (v 0) 0) w + α (vec2T 0 (u 1)) (vec2T 0 (v 1)) w) =
      α u v (vec2T 1 0) * w 0 + α u v (vec2T 0 1) * w 1 := by
    have hsum : α (vec2T (u 0) 0) (vec2T (v 0) 0) w + α (vec2T (u 0) 0) (vec2T 0 (v 1)) w +
        (α (vec2T 0 (u 1)) (vec2T (v 0) 0) w + α (vec2T 0 (u 1)) (vec2T 0 (v 1)) w) = α u v w := by
      conv_rhs => rw [hu, hv]; simp only [map_add, LinearMap.add_apply]
      ring
    rw [hsum]
    conv_lhs => rw [hw]; simp only [map_add, map_smul, smul_eq_mul]
    ring
  simp only [Prod.snd_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    koszulSign_zsmul_realT, ks00T, ks01T, ks10T, ks11T, x₀, x₁, y₀, y₁, dualConnRep_conn11T_apply,
    vec2T_zero, vec2T_one, dual2T_apply]
  linarith

private theorem tStarForm_tStarBase_apply (u v : Fin 2 → ℝ) (p₁ q₁ p₂ q₂ : ℝ) :
    LieSuperalgebra.tStarForm tStarBaseGrading (u, dual2T p₁ q₁) (v, dual2T p₂ q₂) =
      (p₁ * v 0 - p₂ * u 0) + (q₁ * v 1 + q₂ * u 1) := by
  rw [LieSuperalgebra.tStarForm_apply, parityInvolution_tStarBase]
  simp only [dual2T_apply, vec2T_zero, vec2T_one]; ring

private theorem map_span_pair_eq_range_inrT
    (e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ))
    (a₁ a₂ : Fin 4 → ℝ) (h1 : (e a₁).1 = 0) (h2 : (e a₂).1 = 0)
    (hspan : ∀ ξ : Module.Dual ℝ (Fin 2 → ℝ), ∃ c₁ c₂ : ℝ, c₁ • e a₁ + c₂ • e a₂ = (0, ξ)) :
    Submodule.map e.toLinearMap (Submodule.span ℝ {a₁, a₂}) =
      LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) := by
  ext ⟨u, ξ⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inr_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨c₁, c₂, rfl⟩
    refine ⟨ξ, Prod.ext ?_ rfl⟩
    have hfst := congrArg Prod.fst hxe
    simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, h1, h2, smul_zero, add_zero] at hfst
    exact hfst
  · rintro ⟨η, hη⟩; cases hη; rcases hspan ξ with ⟨c₁, c₂, hc⟩
    refine ⟨c₁ • a₁ + c₂ • a₂, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩, ?_⟩
    simp only [map_add, map_smul, hc]

private theorem map_span_pair_eq_range_inlT
    (e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ))
    (n₁ n₂ : Fin 4 → ℝ) (h1 : (e n₁).2 = 0) (h2 : (e n₂).2 = 0)
    (hspan : ∀ u : Fin 2 → ℝ, ∃ c₁ c₂ : ℝ, c₁ • e n₁ + c₂ • e n₂ = (u, 0)) :
    Submodule.map e.toLinearMap (Submodule.span ℝ {n₁, n₂}) =
      LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) := by
  ext ⟨u, ξ⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inl_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨c₁, c₂, rfl⟩
    refine ⟨u, Prod.ext rfl ?_⟩
    have hsnd := congrArg Prod.snd hxe
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, h1, h2, smul_zero, add_zero] at hsnd
    exact hsnd
  · rintro ⟨v, hv⟩; cases hv; rcases hspan u with ⟨c₁, c₂, hc⟩
    refine ⟨c₁ • n₁ + c₂ • n₂, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩, ?_⟩
    simp only [map_add, map_smul, hc]

/-- Scaled diagonal equivalence `e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, c u₀*)`, `e₃ ↦ (0, u₁*)`,
`e₄ ↦ (u₁, 0)` for `c ≠ 0`. -/
def mkDiagIsoT (c : ℝ) (hc : c ≠ 0) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2T (x 0) (x 3), dual2T (c * x 1) (x 2))
  map_add' _ _ := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2T_apply]; ring)
  map_smul' _ _ := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2T_apply]; ring)
  invFun y := vec4 (y.1 0) (c⁻¹ * y.2 (vec2T 1 0)) (y.2 (vec2T 0 1)) (y.1 1)
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · simp
    · simp only [vec4_one, dual2T_apply, vec2T_zero, vec2T_one]; field_simp [hc]; ring
    · simp [dual2T_apply]
    · simp
  right_inv y := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2T y.2]
      simp only [vec4_one, vec4_two, dual2T_apply]
      field_simp [hc])

private theorem mkDiagIsoT_grading (c : ℝ) (hc : c ≠ 0) (i : ZMod 2) (x : Fin 4 → ℝ) :
    x ∈ grading22 i ↔ mkDiagIsoT c hc x ∈ LieSuperalgebra.tStarGrading tStarBaseGrading i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_tStarGrading_iff]
    change (x 2 = 0 ∧ x 3 = 0) ↔
      vec2T (x 0) (x 3) ∈ tStarBaseGrading 0 ∧
        dual2T (c * x 1) (x 2) ∈ LieSuperalgebra.dualGrading tStarBaseGrading 0
    rw [mem_tStarBaseGrading_zero_iff, dual2T_mem_dualGrading_zero_iff, vec2T_one, and_comm]
  · rw [mem_grading22_one_iff, LieSuperalgebra.mem_tStarGrading_iff]
    change (x 0 = 0 ∧ x 1 = 0) ↔
      vec2T (x 0) (x 3) ∈ tStarBaseGrading 1 ∧
        dual2T (c * x 1) (x 2) ∈ LieSuperalgebra.dualGrading tStarBaseGrading 1
    rw [mem_tStarBaseGrading_one_iff, dual2T_mem_dualGrading_one_iff, vec2T_zero]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by simp [h1]⟩,
      fun ⟨h0, h1⟩ ↦ ⟨h0, (mul_eq_zero.mp h1).resolve_left hc⟩⟩

private theorem mkDiagIsoT_map_inr (c : ℝ) (hc : c ≠ 0) :
    Submodule.map (mkDiagIsoT c hc).toLinearMap (Submodule.span ℝ {e2, e3}) =
      LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) :=
  map_span_pair_eq_range_inrT (mkDiagIsoT c hc) e2 e3
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [mkDiagIsoT])
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [mkDiagIsoT])
    fun ξ ↦ ⟨c⁻¹ * ξ (vec2T 1 0), ξ (vec2T 0 1), Prod.ext
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [mkDiagIsoT])
      (LinearMap.ext fun w ↦ by
        conv_rhs => rw [dual_eq_dual2T ξ]
        simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          e2_apply, e3_apply, dual2T_apply]
        norm_num; field_simp [hc])⟩

private theorem mkDiagIsoT_map_inl (c : ℝ) (hc : c ≠ 0) :
    Submodule.map (mkDiagIsoT c hc).toLinearMap (Submodule.span ℝ {e1, e4}) =
      LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) :=
  map_span_pair_eq_range_inlT (mkDiagIsoT c hc) e1 e4
    (LinearMap.ext fun w ↦ by simp [mkDiagIsoT, dual2T_apply])
    (LinearMap.ext fun w ↦ by simp [mkDiagIsoT, dual2T_apply])
    fun u ↦ ⟨u 0, u 1, Prod.ext
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [mkDiagIsoT])
      (LinearMap.ext fun w ↦ by simp [mkDiagIsoT, dual2T_apply])⟩

/-! ### 1. `D^7_{p, -p}` (Section 4 items 5 & 6b, including `D^7_{1, -1}` even) -/

/-- Base `(1|1)` Lie superalgebra `[u₀, u₁] = -p u₁` for `D^7_{p, -p}`. -/
@[instance_reducible]
def lsaBaseD7Opposite (p : ℝ) : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T (-p) 0 (by ring)

/-- Torsion-free flat connection on `lsaBaseD7Opposite p`: `∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -p u₁`. -/
def connD7Opposite (p : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T (-1) (-p) 0 0

theorem isTorsionFreeFlat_connD7Opposite (p : ℝ) :
    let _ := lsaBaseD7Opposite p
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading (connD7Opposite p) :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `T*`-extension Lie superalgebra for `D^7_{p, -p}` with zero cocycle. -/
@[instance_reducible]
def tStarLsaD7Opposite (p : ℝ) :
    LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseD7Opposite p
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading (connD7Opposite p) 0
    (isTorsionFreeFlat_connD7Opposite p).isConnection
    (isTorsionFreeFlat_connD7Opposite p).isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `D^7_{p, -p}` with its `T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, u₀*)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (u₁, 0)`. -/
def isoD7Opposite : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) :=
  mkDiagIsoT 1 one_ne_zero

/-- Section 4 items 5 & 6b: `D^7_{p, -p}` with orthosymplectic form `omegaD7Opposite` is
strongly polarized QF-isomorphic to the `T*`-extension of `(lsaBaseD7Opposite p, connD7Opposite p)`
with trivial cocycle `α = 0`. -/
theorem tStarIso_D7Opposite (p : ℝ) :
    let _ := lsaD7 p (-p)
    let _ := tStarLsaD7Opposite p
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaD7Opposite (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD7Opposite := by
  let _ := lsaD7 p (-p)
  let _ := tStarLsaD7Opposite p
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨mkDiagIsoT_grading 1 one_ne_zero, fun x y ↦ ?_⟩, fun x y ↦ ?_,
    mkDiagIsoT_map_inr 1 one_ne_zero, mkDiagIsoT_map_inl 1 one_ne_zero⟩
  · let _ := lsaBaseD7Opposite p
    change mkDiagIsoT 1 one_ne_zero ((lsaD7 p (-p)).bracket x y) =
      (tStarLsaD7Opposite p).bracket (vec2T (x 0) (x 3), dual2T (1 * x 1) (x 2))
        (vec2T (y 0) (y 3), dual2T (1 * y 1) (y 2))
    rw [show (tStarLsaD7Opposite p).bracket _ _ = _ from
      tStar11_bracket_apply (by ring) 0 (isTorsionFreeFlat_connD7Opposite p)
        (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp [mkDiagIsoT, lsaD7_bracket_apply]
      · simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7_bracket_apply, vec4_three, vec2T_zero, vec2T_one])
      (LinearMap.ext fun w ↦ by
        simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7_bracket_apply, vec4_one, vec4_two, vec2T_zero, vec2T_one, dual2T_apply,
          LinearMap.zero_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading (vec2T (x 0) (x 3), dual2T (1 * x 1) (x 2))
      (vec2T (y 0) (y 3), dual2T (1 * y 1) (y 2)) = omegaD7Opposite x y
    rw [tStarForm_tStarBase_apply, omegaD7Opposite_apply]; simp only [vec2T_zero, vec2T_one]; ring

/-- Corollary (Section 4 item 6b): `D^7_{1, -1}` with even form `omegaD7Opposite` is a
`T*`-extension. -/
theorem tStarIso_D7_1_neg1 :
    let _ := lsaD7 1 (-1)
    let _ := tStarLsaD7Opposite 1
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaD7Opposite (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD7Opposite :=
  tStarIso_D7Opposite 1

/-! ### 2. `(D^7_{1/2, 1/2})^2` (Section 4 item 12) -/

/-- Base `(1|1)` Lie superalgebra `[u₀, u₁] = (1/2) u₁` for `(D^7_{1/2, 1/2})^2`. -/
@[instance_reducible]
def lsaBaseD7Half2 : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T (1 / 2) 0 (by ring)

/-- Torsion-free flat connection on `lsaBaseD7Half2`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -(1/2) u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = 0`. -/
def connD7Half2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T (-1) (-(1 / 2)) (-1) 0

theorem isTorsionFreeFlat_connD7Half2 :
    let _ := lsaBaseD7Half2
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading connD7Half2 :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `T*`-extension Lie superalgebra for `(D^7_{1/2, 1/2})^2`. -/
@[instance_reducible]
def tStarLsaD7Half2 : LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseD7Half2
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading connD7Half2 0
    isTorsionFreeFlat_connD7Half2.isConnection isTorsionFreeFlat_connD7Half2.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `(D^7_{1/2, 1/2})^2` with its `T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, u₀*)`, `e₃ ↦ ((1/2) u₁, -u₁*)`, `e₄ ↦ (-(1/2) u₁, -u₁*)`. -/
def isoD7Half2 : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2T (x 0) ((1 / 2) * (x 2 - x 3)), dual2T (x 1) (-(x 2 + x 3)))
  map_add' _ _ := Prod.ext
    (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp
      · simp only [Prod.fst_add, Pi.add_apply, vec2T_one]; ring)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2T_apply]; ring)
  map_smul' _ _ := Prod.ext
    (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp
      · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, vec2T_one]; ring)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2T_apply]; ring)
  invFun y := vec4 (y.1 0) (y.2 (vec2T 1 0))
    (y.1 1 - (1 / 2) * y.2 (vec2T 0 1)) (-y.1 1 - (1 / 2) * y.2 (vec2T 0 1))
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · simp
    · simp [dual2T_apply]
    · simp only [vec4_two, vec2T_zero, vec2T_one, dual2T_apply]; ring
    · simp only [vec4_three, vec2T_zero, vec2T_one, dual2T_apply]; ring
  right_inv y := Prod.ext
    (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp
      · simp only [vec4_two, vec4_three, vec2T_one]; ring)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2T y.2]
      simp only [vec4_one, vec4_two, vec4_three, dual2T_apply]; ring)

/-- Section 4 item 12: `(D^7_{1/2, 1/2})^2` with orthosymplectic form `omegaD7Half2` is strongly
polarized QF-isomorphic to the `T*`-extension of `(lsaBaseD7Half2, connD7Half2)` with `α = 0`. -/
theorem tStarIso_D7Half2 :
    let _ := lsaD7Half2
    let _ := tStarLsaD7Half2
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaD7Half2 (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3 + e4}) (Submodule.span ℝ {e1, e3 - e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD7Half2 := by
  let _ := lsaD7Half2
  let _ := tStarLsaD7Half2
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨fun i x ↦ ?_, fun x y ↦ ?_⟩, fun x y ↦ ?_, ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_tStarGrading_iff]
      change (x 2 = 0 ∧ x 3 = 0) ↔
        vec2T (x 0) ((1 / 2) * (x 2 - x 3)) ∈ tStarBaseGrading 0 ∧
          dual2T (x 1) (-(x 2 + x 3)) ∈ LieSuperalgebra.dualGrading tStarBaseGrading 0
      rw [mem_tStarBaseGrading_zero_iff, dual2T_mem_dualGrading_zero_iff, vec2T_one]
      exact ⟨fun ⟨h2, h3⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [mem_grading22_one_iff, LieSuperalgebra.mem_tStarGrading_iff]
      change (x 0 = 0 ∧ x 1 = 0) ↔
        vec2T (x 0) ((1 / 2) * (x 2 - x 3)) ∈ tStarBaseGrading 1 ∧
          dual2T (x 1) (-(x 2 + x 3)) ∈ LieSuperalgebra.dualGrading tStarBaseGrading 1
      rw [mem_tStarBaseGrading_one_iff, dual2T_mem_dualGrading_one_iff, vec2T_zero]
  · let _ := lsaBaseD7Half2
    change isoD7Half2 (lsaD7Half2.bracket x y) =
      tStarLsaD7Half2.bracket (vec2T (x 0) ((1 / 2) * (x 2 - x 3)), dual2T (x 1) (-(x 2 + x 3)))
        (vec2T (y 0) ((1 / 2) * (y 2 - y 3)), dual2T (y 1) (-(y 2 + y 3)))
    rw [show tStarLsaD7Half2.bracket _ _ = _ from
      tStar11_bracket_apply (by ring) 0 isTorsionFreeFlat_connD7Half2
        (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7Half2_bracket_apply, vec4_zero, vec4_two, vec4_three, vec2T_zero, vec2T_one]; ring))
      (LinearMap.ext fun w ↦ by
        simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7Half2_bracket_apply, vec4_one, vec4_two, vec4_three, vec2T_zero, vec2T_one,
          dual2T_apply, LinearMap.zero_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading
      (vec2T (x 0) ((1 / 2) * (x 2 - x 3)), dual2T (x 1) (-(x 2 + x 3)))
      (vec2T (y 0) ((1 / 2) * (y 2 - y 3)), dual2T (y 1) (-(y 2 + y 3))) = omegaD7Half2 x y
    rw [tStarForm_tStarBase_apply, omegaD7Half2_apply]; simp only [vec2T_zero, vec2T_one]; ring
  · refine map_span_pair_eq_range_inrT isoD7Half2 e2 (e3 + e4)
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoD7Half2])
      (funext fun k ↦ by
        rcases fin2T_cases k with rfl | rfl <;>
          (simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
            e3_apply, e4_apply, vec2T_zero, vec2T_one, Pi.zero_apply]; norm_num))
      fun ξ ↦ ⟨ξ (vec2T 1 0), -(1 / 2) * ξ (vec2T 0 1), Prod.ext
        (funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl <;>
            (simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              e2_apply, e3_apply, e4_apply, vec2T_zero, vec2T_one, Pi.zero_apply]; norm_num))
        (LinearMap.ext fun w ↦ by
          conv_rhs => rw [dual_eq_dual2T ξ]
          simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            Pi.add_apply, e2_apply, e3_apply, e4_apply, dual2T_apply]; norm_num; ring)⟩
  · refine map_span_pair_eq_range_inlT isoD7Half2 e1 (e3 - e4)
      (LinearMap.ext fun w ↦ by simp [isoD7Half2, dual2T_apply])
      (LinearMap.ext fun w ↦ by
        simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
          e3_apply, e4_apply, dual2T_apply, LinearMap.zero_apply]; norm_num)
      fun u ↦ ⟨u 0, u 1, Prod.ext
        (funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl <;>
            (simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              e1_apply, e3_apply, e4_apply, vec2T_zero, vec2T_one]; norm_num))
        (LinearMap.ext fun w ↦ by
          simp only [isoD7Half2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            Pi.sub_apply, e1_apply, e3_apply, e4_apply, dual2T_apply, LinearMap.zero_apply]
          norm_num)⟩

/-! ### 3. `(D^7_{1-p, p})` (Section 4 item 14) -/

/-- Base `(1|1)` Lie superalgebra `[u₀, u₁] = (1 - p) u₁` for `(D^7_{1-p, p})`. -/
@[instance_reducible]
def lsaBaseD7OneMinusP (p : ℝ) : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T (1 - p) 0 (by ring)

/-- Torsion-free flat connection on `lsaBaseD7OneMinusP p`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -p u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = 0`. -/
def connD7OneMinusP (p : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T (-1) (-p) (-1) 0

theorem isTorsionFreeFlat_connD7OneMinusP (p : ℝ) :
    let _ := lsaBaseD7OneMinusP p
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading (connD7OneMinusP p) :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `T*`-extension Lie superalgebra for `(D^7_{1-p, p})`. -/
@[instance_reducible]
def tStarLsaD7OneMinusP (p : ℝ) :
    LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseD7OneMinusP p
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading (connD7OneMinusP p) 0
    (isTorsionFreeFlat_connD7OneMinusP p).isConnection
    (isTorsionFreeFlat_connD7OneMinusP p).isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `(D^7_{1-p, p})` with its `T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, -u₀*)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (u₁, 0)`. -/
def isoD7OneMinusP : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) :=
  mkDiagIsoT (-1) (by norm_num)

/-- Section 4 item 14: `(D^7_{1-p, p})` with orthosymplectic form `omegaD7OneMinusP` is strongly
polarized QF-isomorphic to the `T*`-extension of `(lsaBaseD7OneMinusP p, connD7OneMinusP p)` with
`α = 0`. -/
theorem tStarIso_D7OneMinusP (p : ℝ) :
    let _ := lsaD7OneMinusP p
    let _ := tStarLsaD7OneMinusP p
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaD7OneMinusP (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD7OneMinusP := by
  let _ := lsaD7OneMinusP p
  let _ := tStarLsaD7OneMinusP p
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨mkDiagIsoT_grading (-1) (by norm_num), fun x y ↦ ?_⟩, fun x y ↦ ?_,
    mkDiagIsoT_map_inr (-1) (by norm_num), mkDiagIsoT_map_inl (-1) (by norm_num)⟩
  · let _ := lsaBaseD7OneMinusP p
    change mkDiagIsoT (-1) (by norm_num) ((lsaD7OneMinusP p).bracket x y) =
      (tStarLsaD7OneMinusP p).bracket (vec2T (x 0) (x 3), dual2T (-1 * x 1) (x 2))
        (vec2T (y 0) (y 3), dual2T (-1 * y 1) (y 2))
    rw [show (tStarLsaD7OneMinusP p).bracket _ _ = _ from
      tStar11_bracket_apply (by ring) 0 (isTorsionFreeFlat_connD7OneMinusP p)
        (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp [mkDiagIsoT, lsaD7OneMinusP_bracket_apply]
      · simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7OneMinusP_bracket_apply, vec4_three, vec2T_zero, vec2T_one])
      (LinearMap.ext fun w ↦ by
        simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7OneMinusP_bracket_apply, vec4_one, vec4_two, vec2T_zero, vec2T_one, dual2T_apply,
          LinearMap.zero_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading (vec2T (x 0) (x 3), dual2T (-1 * x 1) (x 2))
      (vec2T (y 0) (y 3), dual2T (-1 * y 1) (y 2)) = omegaD7OneMinusP x y
    rw [tStarForm_tStarBase_apply, omegaD7OneMinusP_apply]; simp only [vec2T_zero, vec2T_one]; ring

/-! ### 4. `(D^{10}_0)^1` even (Section 4 item 17b) -/

/-- Base `(1|1)` Lie superalgebra `[u₁, u₁] = u₀` for `(D^{10}_0)^1` even. -/
@[instance_reducible]
def lsaBaseD10Zero1Even : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T 0 1 (by ring)

/-- Torsion-free flat connection on `lsaBaseD10Zero1Even`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = (1/2) u₀`. -/
def connD10Zero1Even : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T (-1) (-1) (-1) (1 / 2)

theorem isTorsionFreeFlat_connD10Zero1Even :
    let _ := lsaBaseD10Zero1Even
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading connD10Zero1Even :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `T*`-extension Lie superalgebra for `(D^{10}_0)^1` even. -/
@[instance_reducible]
def tStarLsaD10Zero1Even : LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseD10Zero1Even
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading connD10Zero1Even 0
    isTorsionFreeFlat_connD10Zero1Even.isConnection isTorsionFreeFlat_connD10Zero1Even.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `(D^{10}_0)^1` even with its `T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, 2 u₀*)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (u₁, 0)`. -/
def isoD10Zero1Even : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) :=
  mkDiagIsoT 2 (by norm_num)

/-- Section 4 item 17b: `(D^{10}_0)^1` with orthosymplectic form `omegaD10Zero1Even` is strongly
polarized QF-isomorphic to the `T*`-extension of `(lsaBaseD10Zero1Even, connD10Zero1Even)` with
`α = 0`. -/
theorem tStarIso_D10Zero1Even :
    let _ := lsaD10Zero1
    let _ := tStarLsaD10Zero1Even
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaD10Zero1Even (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD10Zero1Even := by
  let _ := lsaD10Zero1
  let _ := tStarLsaD10Zero1Even
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨mkDiagIsoT_grading 2 (by norm_num), fun x y ↦ ?_⟩, fun x y ↦ ?_,
    mkDiagIsoT_map_inr 2 (by norm_num), mkDiagIsoT_map_inl 2 (by norm_num)⟩
  · let _ := lsaBaseD10Zero1Even
    change mkDiagIsoT 2 (by norm_num) (lsaD10Zero1.bracket x y) =
      tStarLsaD10Zero1Even.bracket (vec2T (x 0) (x 3), dual2T (2 * x 1) (x 2))
        (vec2T (y 0) (y 3), dual2T (2 * y 1) (y 2))
    rw [show tStarLsaD10Zero1Even.bracket _ _ = _ from
      tStar11_bracket_apply (by ring) 0 isTorsionFreeFlat_connD10Zero1Even
        (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD10Zero1_bracket_apply, vec4_zero, vec4_three, vec2T_zero, vec2T_one]; ring))
      (LinearMap.ext fun w ↦ by
        simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD10Zero1_bracket_apply, vec4_one, vec4_two, vec2T_zero, vec2T_one, dual2T_apply,
          LinearMap.zero_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading (vec2T (x 0) (x 3), dual2T (2 * x 1) (x 2))
      (vec2T (y 0) (y 3), dual2T (2 * y 1) (y 2)) = omegaD10Zero1Even x y
    rw [tStarForm_tStarBase_apply, omegaD10Zero1Even_apply]
    simp only [vec2T_zero, vec2T_one]; ring

/-! ### 5. `(D^{10}_0)^2` even (Section 4 item 18b, repaired `e₂ = -2 e₁*`) -/

/-- Base `(1|1)` Lie superalgebra `[u₁, u₁] = -u₀` for `(D^{10}_0)^2` even. -/
@[instance_reducible]
def lsaBaseD10Zero2Even : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T 0 (-1) (by ring)

/-- Torsion-free flat connection on `lsaBaseD10Zero2Even`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = -(1/2) u₀`. -/
def connD10Zero2Even : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T (-1) (-1) (-1) (-(1 / 2))

theorem isTorsionFreeFlat_connD10Zero2Even :
    let _ := lsaBaseD10Zero2Even
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading connD10Zero2Even :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `T*`-extension Lie superalgebra for `(D^{10}_0)^2` even. -/
@[instance_reducible]
def tStarLsaD10Zero2Even : LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseD10Zero2Even
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading connD10Zero2Even 0
    isTorsionFreeFlat_connD10Zero2Even.isConnection isTorsionFreeFlat_connD10Zero2Even.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `(D^{10}_0)^2` even with its `T*`-extension
(repaired basis scaling `e₂ = -2 u₀*`):
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, -2 u₀*)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (u₁, 0)`. -/
def isoD10Zero2Even : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) :=
  mkDiagIsoT (-2) (by norm_num)

/-- Section 4 item 18b: `(D^{10}_0)^2` with repaired orthosymplectic form `omegaD10Zero2Even` is
strongly polarized QF-isomorphic to the `T*`-extension of
`(lsaBaseD10Zero2Even, connD10Zero2Even)` with `α = 0`. -/
theorem tStarIso_D10Zero2Even :
    let _ := lsaD10Zero2
    let _ := tStarLsaD10Zero2Even
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaD10Zero2Even (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD10Zero2Even := by
  let _ := lsaD10Zero2
  let _ := tStarLsaD10Zero2Even
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨mkDiagIsoT_grading (-2) (by norm_num), fun x y ↦ ?_⟩, fun x y ↦ ?_,
    mkDiagIsoT_map_inr (-2) (by norm_num), mkDiagIsoT_map_inl (-2) (by norm_num)⟩
  · let _ := lsaBaseD10Zero2Even
    change mkDiagIsoT (-2) (by norm_num) (lsaD10Zero2.bracket x y) =
      tStarLsaD10Zero2Even.bracket (vec2T (x 0) (x 3), dual2T (-2 * x 1) (x 2))
        (vec2T (y 0) (y 3), dual2T (-2 * y 1) (y 2))
    rw [show tStarLsaD10Zero2Even.bracket _ _ = _ from
      tStar11_bracket_apply (by ring) 0 isTorsionFreeFlat_connD10Zero2Even
        (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD10Zero2_bracket_apply, vec4_zero, vec4_three, vec2T_zero, vec2T_one]; ring))
      (LinearMap.ext fun w ↦ by
        simp only [mkDiagIsoT, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD10Zero2_bracket_apply, vec4_one, vec4_two, vec2T_zero, vec2T_one, dual2T_apply,
          LinearMap.zero_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading (vec2T (x 0) (x 3), dual2T (-2 * x 1) (x 2))
      (vec2T (y 0) (y 3), dual2T (-2 * y 1) (y 2)) = omegaD10Zero2Even x y
    rw [tStarForm_tStarBase_apply, omegaD10Zero2Even_apply]
    simp only [vec2T_zero, vec2T_one]; ring

/-! ### 6. `(C^1_1 + A)` (Section 4 item 23, nontrivial cyclic `2`-cocycle) -/

/-- Abelian `(1|1)` base Lie superalgebra for `(C^1_1 + A)`. -/
@[instance_reducible]
def lsaBaseC1OnePlusA : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T 0 0 (by ring)

/-- Torsion-free flat connection on `lsaBaseC1OnePlusA`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = 0`. -/
def connC1OnePlusA : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T (-1) (-1) (-1) 0

theorem isTorsionFreeFlat_connC1OnePlusA :
    let _ := lsaBaseC1OnePlusA
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading connC1OnePlusA :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- Nontrivial cyclic `2`-cocycle `α = u₀* ⊗ (u₁* ∧ u₁*) + u₁* ⊗ (u₀* ∧ u₁*)` for `(C^1_1 + A)`:
`α u₀ u₁ = u₁*`, `α u₁ u₀ = -u₁*`, `α u₁ u₁ = -2 u₀*`, `α u₀ u₀ = 0`. -/
def cocycleC1OnePlusA :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ dual2T (-2 * u 1 * v 1) (u 0 * v 1 - u 1 * v 0))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.add_apply, Pi.add_apply, dual2T_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, dual2T_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.add_apply, Pi.add_apply, dual2T_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, dual2T_apply]; ring)

@[simp] theorem cocycleC1OnePlusA_apply (u v : Fin 2 → ℝ) :
    cocycleC1OnePlusA u v = dual2T (-2 * u 1 * v 1) (u 0 * v 1 - u 1 * v 0) := by rfl

/-- `cocycleC1OnePlusA` is a Chevalley–Eilenberg super `2`-cocycle for
`dualConnRep tStarBaseGrading connC1OnePlusA`. -/
theorem isSuperTwoCocycle_cocycleC1OnePlusA :
    let _ := lsaBaseC1OnePlusA
    LieSuperalgebra.IsSuperTwoCocycle tStarBaseGrading
      (LieSuperalgebra.dualGrading tStarBaseGrading)
      (LieSuperalgebra.dualConnRep tStarBaseGrading connC1OnePlusA)
      cocycleC1OnePlusA := by
  let _ := lsaBaseC1OnePlusA
  rw [LieSuperalgebra.isSuperTwoCocycle_iff]
  refine ⟨fun i j u v hu hv ↦ ?_, fun i j u v hu hv ↦ ?_, fun i j k u v w hu hv hw ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add, cocycleC1OnePlusA_apply, dual2T_mem_dualGrading_zero_iff]
      rw [mem_tStarBaseGrading_zero_iff.mp hu, mem_tStarBaseGrading_zero_iff.mp hv]; ring
    · rw [zero_add, cocycleC1OnePlusA_apply, dual2T_mem_dualGrading_one_iff]
      rw [mem_tStarBaseGrading_zero_iff.mp hu]; ring
    · rw [add_zero, cocycleC1OnePlusA_apply, dual2T_mem_dualGrading_one_iff]
      rw [mem_tStarBaseGrading_zero_iff.mp hv]; ring
    · rw [zmod2T_one_add_one, cocycleC1OnePlusA_apply, dual2T_mem_dualGrading_zero_iff]
      rw [mem_tStarBaseGrading_one_iff.mp hu, mem_tStarBaseGrading_one_iff.mp hv]; ring
  · refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.neg_apply, LinearMap.smul_apply, koszulSign_zsmul_realT]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [cocycleC1OnePlusA_apply, dual2T_apply, ks00T,
        mem_tStarBaseGrading_zero_iff.mp hu, mem_tStarBaseGrading_zero_iff.mp hv]; ring
    · simp only [cocycleC1OnePlusA_apply, dual2T_apply, ks01T,
        mem_tStarBaseGrading_zero_iff.mp hu, mem_tStarBaseGrading_one_iff.mp hv]; ring
    · simp only [cocycleC1OnePlusA_apply, dual2T_apply, ks10T,
        mem_tStarBaseGrading_one_iff.mp hu, mem_tStarBaseGrading_zero_iff.mp hv]; ring
    · simp only [cocycleC1OnePlusA_apply, dual2T_apply, ks11T,
        mem_tStarBaseGrading_one_iff.mp hu, mem_tStarBaseGrading_one_iff.mp hv]; ring
  · refine LinearMap.ext fun z ↦ ?_
    have hbr : ∀ a b, LieSuperalgebra.bracket tStarBaseGrading a b = 0 :=
      fun a b ↦ funext fun k ↦ by
        change (lsa11T 0 0 (by ring)).bracket a b k = 0
        rcases fin2T_cases k with rfl | rfl <;> simp [lsa11T_bracket_apply]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      koszulSign_zsmul_realT, cocycleC1OnePlusA_apply, hbr, map_zero, connC1OnePlusA,
      dualConnRep_conn11T_apply]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl <;>
      simp only [mem_tStarBaseGrading_zero_iff, mem_tStarBaseGrading_one_iff] at hu hv hw <;>
      (simp only [ks00T, ks01T, ks10T, ks11T, hu, hv, hw]; ring)

/-- `cocycleC1OnePlusA` is cyclic, ensuring `tStarForm` is closed on `(C^1_1 + A)`. -/
theorem isCyclicTwoCocycle_cocycleC1OnePlusA :
    LieSuperalgebra.IsCyclicTwoCocycle tStarBaseGrading cocycleC1OnePlusA := by
  rw [LieSuperalgebra.isCyclicTwoCocycle_iff]
  intro i j k u v w hu hv hw
  simp only [koszulSign_zsmul_realT, cocycleC1OnePlusA_apply, dual2T_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp only [mem_tStarBaseGrading_zero_iff, mem_tStarBaseGrading_one_iff] at hu hv hw <;>
    (simp only [ks00T, ks01T, ks10T, ks11T, hu, hv, hw]; ring)

/-- `T*`-extension Lie superalgebra for `(C^1_1 + A)` with nontrivial cyclic `2`-cocycle. -/
@[instance_reducible]
def tStarLsaC1OnePlusA : LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseC1OnePlusA
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading connC1OnePlusA cocycleC1OnePlusA
    isTorsionFreeFlat_connC1OnePlusA.isConnection isTorsionFreeFlat_connC1OnePlusA.isFlat
    isSuperTwoCocycle_cocycleC1OnePlusA

/-- Linear equivalence identifying `(C^1_1 + A)` with its `T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, (1/2) u₀*)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (-(1/2) u₁, (1/2) u₁*)`
(so `x = e₃ - 2 e₄ ↦ (u₁, 0)`). -/
def isoC1OnePlusA : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2T (x 0) (-(1 / 2) * x 3), dual2T ((1 / 2) * x 1) (x 2 + (1 / 2) * x 3))
  map_add' _ _ := Prod.ext
    (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp
      · simp only [Prod.fst_add, Pi.add_apply, vec2T_one]; ring)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2T_apply]; ring)
  map_smul' _ _ := Prod.ext
    (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp
      · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, vec2T_one]; ring)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2T_apply]; ring)
  invFun y := vec4 (y.1 0) (2 * y.2 (vec2T 1 0)) (y.2 (vec2T 0 1) + y.1 1) (-2 * y.1 1)
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · simp
    · simp only [vec4_one, vec2T_zero, vec2T_one, dual2T_apply]; ring
    · simp only [vec4_two, vec2T_zero, vec2T_one, dual2T_apply]; ring
    · simp only [vec4_three, vec2T_one]; ring
  right_inv y := Prod.ext
    (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl
      · simp
      · simp only [vec4_three, vec2T_one]; ring)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2T y.2]
      simp only [vec4_one, vec4_two, vec4_three, dual2T_apply]; ring)

/-- Section 4 item 23: `(C^1_1 + A)` with orthosymplectic form `omegaC1OnePlusA` is strongly
polarized QF-isomorphic to the `T*`-extension of `(lsaBaseC1OnePlusA, connC1OnePlusA)` by the
nontrivial cyclic `2`-cocycle `cocycleC1OnePlusA`. -/
theorem tStarIso_C1OnePlusA :
    let _ := lsaC1OnePlusA
    let _ := tStarLsaC1OnePlusA
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaC1OnePlusA (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e3 - (2 : ℝ) • e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoC1OnePlusA := by
  let _ := lsaC1OnePlusA
  let _ := tStarLsaC1OnePlusA
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨fun i x ↦ ?_, fun x y ↦ ?_⟩, fun x y ↦ ?_, ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_tStarGrading_iff]
      change (x 2 = 0 ∧ x 3 = 0) ↔
        vec2T (x 0) (-(1 / 2) * x 3) ∈ tStarBaseGrading 0 ∧
          dual2T ((1 / 2) * x 1) (x 2 + (1 / 2) * x 3) ∈
            LieSuperalgebra.dualGrading tStarBaseGrading 0
      rw [mem_tStarBaseGrading_zero_iff, dual2T_mem_dualGrading_zero_iff, vec2T_one]
      exact ⟨fun ⟨h2, h3⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · rw [mem_grading22_one_iff, LieSuperalgebra.mem_tStarGrading_iff]
      change (x 0 = 0 ∧ x 1 = 0) ↔
        vec2T (x 0) (-(1 / 2) * x 3) ∈ tStarBaseGrading 1 ∧
          dual2T ((1 / 2) * x 1) (x 2 + (1 / 2) * x 3) ∈
            LieSuperalgebra.dualGrading tStarBaseGrading 1
      rw [mem_tStarBaseGrading_one_iff, dual2T_mem_dualGrading_one_iff, vec2T_zero]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith⟩⟩
  · let _ := lsaBaseC1OnePlusA
    change isoC1OnePlusA (lsaC1OnePlusA.bracket x y) =
      tStarLsaC1OnePlusA.bracket
        (vec2T (x 0) (-(1 / 2) * x 3), dual2T ((1 / 2) * x 1) (x 2 + (1 / 2) * x 3))
        (vec2T (y 0) (-(1 / 2) * y 3), dual2T ((1 / 2) * y 1) (y 2 + (1 / 2) * y 3))
    rw [show tStarLsaC1OnePlusA.bracket _ _ = _ from
      tStar11_bracket_apply (by ring) cocycleC1OnePlusA isTorsionFreeFlat_connC1OnePlusA
        isSuperTwoCocycle_cocycleC1OnePlusA _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [isoC1OnePlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaC1OnePlusA_bracket_apply, vec4_zero, vec4_three, vec2T_zero, vec2T_one]; ring))
      (LinearMap.ext fun w ↦ by
        simp only [isoC1OnePlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaC1OnePlusA_bracket_apply, cocycleC1OnePlusA_apply, vec4_one, vec4_two, vec4_three,
          vec2T_zero, vec2T_one, dual2T_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading
      (vec2T (x 0) (-(1 / 2) * x 3), dual2T ((1 / 2) * x 1) (x 2 + (1 / 2) * x 3))
      (vec2T (y 0) (-(1 / 2) * y 3), dual2T ((1 / 2) * y 1) (y 2 + (1 / 2) * y 3)) =
      omegaC1OnePlusA x y
    rw [tStarForm_tStarBase_apply, omegaC1OnePlusA_apply]; simp only [vec2T_zero, vec2T_one]; ring
  · refine map_span_pair_eq_range_inrT isoC1OnePlusA e2 e3
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC1OnePlusA])
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC1OnePlusA])
      fun ξ ↦ ⟨2 * ξ (vec2T 1 0), ξ (vec2T 0 1), Prod.ext
        (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC1OnePlusA])
        (LinearMap.ext fun w ↦ by
          conv_rhs => rw [dual_eq_dual2T ξ]
          simp only [isoC1OnePlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            e2_apply, e3_apply, dual2T_apply]; norm_num; ring)⟩
  · refine map_span_pair_eq_range_inlT isoC1OnePlusA e1 (e3 - (2 : ℝ) • e4)
      (LinearMap.ext fun w ↦ by simp [isoC1OnePlusA, dual2T_apply])
      (LinearMap.ext fun w ↦ by
        simp only [isoC1OnePlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply, dual2T_apply,
          LinearMap.zero_apply]; norm_num)
      fun u ↦ ⟨u 0, u 1, Prod.ext
        (funext fun k ↦ by
          rcases fin2T_cases k with rfl | rfl <;>
            (simp only [isoC1OnePlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
              Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              e1_apply, e3_apply, e4_apply, vec2T_zero, vec2T_one]; norm_num))
        (LinearMap.ext fun w ↦ by
          simp only [isoC1OnePlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            Pi.sub_apply, Pi.smul_apply, e1_apply, e3_apply, e4_apply, dual2T_apply,
            LinearMap.zero_apply]; norm_num)⟩

/-! ### 7. `(C^3 + A)` (Section 4 item 26) -/

/-- Base `(1|1)` Lie superalgebra `[u₁, u₁] = u₀` for `(C^3 + A)`. -/
@[instance_reducible]
def lsaBaseC3PlusA : LieSuperalgebra ℝ tStarBaseGrading :=
  lsa11T 0 1 (by ring)

/-- Torsion-free flat connection on `lsaBaseC3PlusA`: `∇ u₁ u₁ = (1/2) u₀` (others zero). -/
def connC3PlusA : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11T 0 0 0 (1 / 2)

theorem isTorsionFreeFlat_connC3PlusA :
    let _ := lsaBaseC3PlusA
    LieSuperalgebra.IsTorsionFreeFlat tStarBaseGrading connC3PlusA :=
  isTorsionFreeFlat_conn11T (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `T*`-extension Lie superalgebra for `(C^3 + A)`. -/
@[instance_reducible]
def tStarLsaC3PlusA : LieSuperalgebra ℝ (LieSuperalgebra.tStarGrading tStarBaseGrading) :=
  let _ := lsaBaseC3PlusA
  LieSuperalgebra.tStarLieSuperalgebra tStarBaseGrading connC3PlusA 0
    isTorsionFreeFlat_connC3PlusA.isConnection isTorsionFreeFlat_connC3PlusA.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `(C^3 + A)` with its `T*`-extension:
`e₁ ↦ (0, 2 u₀*)`, `e₂ ↦ (u₀, 0)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (u₁, 0)`. -/
def isoC3PlusA : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2T (x 1) (x 3), dual2T (2 * x 0) (x 2))
  map_add' _ _ := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2T_apply]; ring)
  map_smul' _ _ := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2T_apply]; ring)
  invFun y := vec4 ((1 / 2) * y.2 (vec2T 1 0)) (y.1 0) (y.2 (vec2T 0 1)) (y.1 1)
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · simp only [vec4_zero, dual2T_apply, vec2T_zero, vec2T_one]; ring
    · simp
    · simp [dual2T_apply]
    · simp
  right_inv y := Prod.ext
    (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2T y.2]
      simp only [vec4_zero, vec4_two, dual2T_apply]; ring)

/-- Section 4 item 26: `(C^3 + A)` with orthosymplectic form `omegaC3PlusA` is strongly
polarized QF-isomorphic to the `T*`-extension of `(lsaBaseC3PlusA, connC3PlusA)` with `α = 0`. -/
theorem tStarIso_C3PlusA :
    let _ := lsaC3PlusA
    let _ := tStarLsaC3PlusA
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.tStarGrading tStarBaseGrading)
      omegaC3PlusA (LieSuperalgebra.tStarForm tStarBaseGrading)
      (Submodule.span ℝ {e1, e3}) (Submodule.span ℝ {e2, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoC3PlusA := by
  let _ := lsaC3PlusA
  let _ := tStarLsaC3PlusA
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨fun i x ↦ ?_, fun x y ↦ ?_⟩, fun x y ↦ ?_, ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_tStarGrading_iff]
      change (x 2 = 0 ∧ x 3 = 0) ↔
        vec2T (x 1) (x 3) ∈ tStarBaseGrading 0 ∧
          dual2T (2 * x 0) (x 2) ∈ LieSuperalgebra.dualGrading tStarBaseGrading 0
      rw [mem_tStarBaseGrading_zero_iff, dual2T_mem_dualGrading_zero_iff, vec2T_one, and_comm]
    · rw [mem_grading22_one_iff, LieSuperalgebra.mem_tStarGrading_iff]
      change (x 0 = 0 ∧ x 1 = 0) ↔
        vec2T (x 1) (x 3) ∈ tStarBaseGrading 1 ∧
          dual2T (2 * x 0) (x 2) ∈ LieSuperalgebra.dualGrading tStarBaseGrading 1
      rw [mem_tStarBaseGrading_one_iff, dual2T_mem_dualGrading_one_iff, vec2T_zero]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h0⟩ ↦ ⟨by linarith, h1⟩⟩
  · let _ := lsaBaseC3PlusA
    change isoC3PlusA (lsaC3PlusA.bracket x y) =
      tStarLsaC3PlusA.bracket (vec2T (x 1) (x 3), dual2T (2 * x 0) (x 2))
        (vec2T (y 1) (y 3), dual2T (2 * y 0) (y 2))
    rw [show tStarLsaC3PlusA.bracket _ _ = _ from
      tStar11_bracket_apply (by ring) 0 isTorsionFreeFlat_connC3PlusA
        (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2T_cases k with rfl | rfl <;>
        (simp only [isoC3PlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaC3PlusA_bracket_apply, vec4_one, vec4_three, vec2T_zero, vec2T_one]; ring))
      (LinearMap.ext fun w ↦ by
        simp only [isoC3PlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaC3PlusA_bracket_apply, vec4_zero, vec4_two, vec2T_zero, vec2T_one, dual2T_apply,
          LinearMap.zero_apply]; ring)
  · change LieSuperalgebra.tStarForm tStarBaseGrading (vec2T (x 1) (x 3), dual2T (2 * x 0) (x 2))
      (vec2T (y 1) (y 3), dual2T (2 * y 0) (y 2)) = omegaC3PlusA x y
    rw [tStarForm_tStarBase_apply, omegaC3PlusA_apply]; simp only [vec2T_zero, vec2T_one]; ring
  · refine map_span_pair_eq_range_inrT isoC3PlusA e1 e3
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC3PlusA])
      (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC3PlusA])
      fun ξ ↦ ⟨(1 / 2) * ξ (vec2T 1 0), ξ (vec2T 0 1), Prod.ext
        (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC3PlusA])
        (LinearMap.ext fun w ↦ by
          conv_rhs => rw [dual_eq_dual2T ξ]
          simp only [isoC3PlusA, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            e1_apply, e3_apply, dual2T_apply]; norm_num; ring)⟩
  · refine map_span_pair_eq_range_inlT isoC3PlusA e2 e4
      (LinearMap.ext fun w ↦ by simp [isoC3PlusA, dual2T_apply])
      (LinearMap.ext fun w ↦ by simp [isoC3PlusA, dual2T_apply])
      fun u ↦ ⟨u 0, u 1, Prod.ext
        (funext fun k ↦ by rcases fin2T_cases k with rfl | rfl <;> simp [isoC3PlusA])
        (LinearMap.ext fun w ↦ by simp [isoC3PlusA, dual2T_apply])⟩

end Papers.arxiv_2410_01520
