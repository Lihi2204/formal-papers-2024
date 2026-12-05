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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 4: `Π T*`-Extensions of Four-Dimensional Real Lie Superalgebras

This module constructs all `Π T*`-extension realizations in Section 4 (Table `tab:PTQF`) of
Bouarroudj–Radu (`arXiv:2410.01520`):
- `D^5` (Section 4 item 1),
- `D^6` (Section 4 item 2, including `lagrangianIdeal_D6`),
- `D^7_{-1, q}` (Section 4 item 4, all `q : ℝ`),
- `D^7_{p, -1}` (Section 4 item 6a at `p = 1` and general `p : ℝ`),
- `D^8_{-1}` (Section 4 item 8),
- `D^{10}_q` for `q ≠ -1` (Section 4 item 10),
- `(D^{10}_0)^1` (odd form, Section 4 item 17a),
- `(D^{10}_0)^2` (odd form, Section 4 item 18a),
- `(2A_{1,1} + 2A)^3_{1/2}` (Section 4 item 21, nontrivial cyclic `2`-cocycle).

Each family is realized on the two-dimensional base superspace `Fin 2 → ℝ` (with parity profile
`1|1`, `2|0`, or `0|2`) equipped with its explicit torsion-free flat connection, cyclic
`2`-cocycle, and `IsStronglyPolarizedQFIso` identifying the `2|2` Backhouse Lie superalgebra and
its Table 1/2 periplectic form (up to the exact sign `-1` induced by the paper's basis choice
`e₂ = -Π(e₄*)`, `e₃ = Π(e₁*)` on `(D^{10}_0)^1` and `(D^{10}_0)^2`) with the `Π T*`-extension.
All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01520

open Superalgebra

/-! ### Two-dimensional base superspace infrastructure for `Π T*`-extensions -/

/-- Explicit two-coordinate vector constructor on `Fin 2 → ℝ`. -/
def vec2P (a b : ℝ) : Fin 2 → ℝ | 0 => a | 1 => b

@[simp] theorem vec2P_zero (a b : ℝ) : vec2P a b 0 = a := by rfl
@[simp] theorem vec2P_one (a b : ℝ) : vec2P a b 1 = b := by rfl

private theorem fin2P_cases (k : Fin 2) : k = 0 ∨ k = 1 := by fin_cases k <;> simp

private theorem vec2P_zero_zero : vec2P 0 0 = 0 :=
  funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> rfl

private theorem koszulSign_zsmul_realP (i j : ZMod 2) (r : ℝ) :
    (koszulSign i j • r : ℝ) = ((koszulSign i j : ℤ) : ℝ) * r := by
  rw [koszulSign_smul_eq_ite, coe_koszulSign]; split_ifs <;> simp

private theorem zmod2P_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private theorem ks00P : ((koszulSign 0 0 : ℤ) : ℝ) = 1 := by simp
private theorem ks01P : ((koszulSign 0 1 : ℤ) : ℝ) = 1 := by simp
private theorem ks10P : ((koszulSign 1 0 : ℤ) : ℝ) = 1 := by simp
private theorem ks11P : ((koszulSign 1 1 : ℤ) : ℝ) = -1 := by simp

/-- Parity profile `1|1` on `Fin 2`. -/
def piPar11 : Fin 2 → ZMod 2 := ![0, 1]
/-- Parity profile `2|0` on `Fin 2`. -/
def piPar20 : Fin 2 → ZMod 2 := ![0, 0]
/-- Parity profile `0|2` on `Fin 2`. -/
def piPar02 : Fin 2 → ZMod 2 := ![1, 1]

@[simp] theorem piPar11_zero : piPar11 0 = 0 := by rfl
@[simp] theorem piPar11_one : piPar11 1 = 1 := by rfl
@[simp] theorem piPar20_zero : piPar20 0 = 0 := by rfl
@[simp] theorem piPar20_one : piPar20 1 = 0 := by rfl
@[simp] theorem piPar02_zero : piPar02 0 = 1 := by rfl
@[simp] theorem piPar02_one : piPar02 1 = 1 := by rfl

/-- Coordinate `ZMod 2`-grading on `Fin 2 → ℝ` determined by a parity profile `q`. -/
def piBaseGrading (q : Fin 2 → ZMod 2) (i : ZMod 2) : Submodule ℝ (Fin 2 → ℝ) where
  carrier := {u : Fin 2 → ℝ | ∀ k : Fin 2, q k ≠ i → u k = 0}
  add_mem' {u v} hu hv k hk := by simp [hu k hk, hv k hk]
  zero_mem' _ _ := rfl
  smul_mem' _ {u} hu k hk := by simp [hu k hk]

@[simp] theorem mem_piBaseGrading_iff {q : Fin 2 → ZMod 2} {i : ZMod 2} {u : Fin 2 → ℝ} :
    u ∈ piBaseGrading q i ↔ ∀ k : Fin 2, q k ≠ i → u k = 0 := by rfl

/-- Canonical `DirectSum.Decomposition` for `piBaseGrading q`. -/
instance instDecompositionPiBaseGrading (q : Fin 2 → ZMod 2) :
    DirectSum.Decomposition (piBaseGrading q) :=
  let mkProj (i : ZMod 2) : (Fin 2 → ℝ) →ₗ[ℝ] ↥(piBaseGrading q i) :=
    { toFun := fun u ↦ ⟨fun k ↦ if q k = i then u k else 0,
        mem_piBaseGrading_iff.mpr fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk⟩
      map_add' := fun u v ↦ Subtype.ext <| funext fun k ↦ by
        change (if q k = i then u k + v k else 0) =
          (if q k = i then u k else 0) + (if q k = i then v k else 0)
        split_ifs <;> simp
      map_smul' := fun r u ↦ Subtype.ext <| funext fun k ↦ by
        change (if q k = i then r * u k else 0) = r * (if q k = i then u k else 0)
        split_ifs <;> simp }
  have hsame : ∀ (i : ZMod 2) (y : ↥(piBaseGrading q i)), mkProj i y.1 = y := fun i y ↦
    Subtype.ext <| funext fun k ↦ by
      change (if q k = i then y.1 k else 0) = y.1 k
      split_ifs with hk; · rfl
      · exact (y.2 k hk).symm
  have hne : ∀ {i j : ZMod 2}, i ≠ j → ∀ (y : ↥(piBaseGrading q i)), mkProj j y.1 = 0 :=
    fun hij y ↦ Subtype.ext <| funext fun k ↦ by
      change (if q k = _ then y.1 k else 0) = 0
      split_ifs with hk; · exact y.2 k (hk ▸ hij.symm)
      · rfl
  DirectSum.Decomposition.ofLinearMap (piBaseGrading q)
    ((DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(piBaseGrading q i)) 0).comp (mkProj 0) +
      (DirectSum.lof ℝ (ZMod 2) (fun i ↦ ↥(piBaseGrading q i)) 1).comp (mkProj 1))
    (LinearMap.ext fun u ↦ funext fun k ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply, mkProj, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply]
      rcases eq_zero_or_eq_one (q k) with h | h <;> simp [h])
    (DirectSum.linearMap_ext ℝ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [hsame 0 y, hne (by decide) y, map_zero, add_zero]
      · rw [hne (by decide) y, hsame 1 y, map_zero, zero_add])

private theorem proj_piBase_apply (q : Fin 2 → ZMod 2) (i : ZMod 2) (u : Fin 2 → ℝ) (k : Fin 2) :
    proj (piBaseGrading q) i u k = if q k = i then u k else 0 := by
  let u₀ : Fin 2 → ℝ := fun j ↦ if q j = 0 then u j else 0
  let u₁ : Fin 2 → ℝ := fun j ↦ if q j = 1 then u j else 0
  have hu : u₀ + u₁ = u := funext fun j ↦ by
    change (if q j = 0 then u j else 0) + (if q j = 1 then u j else 0) = u j
    rcases eq_zero_or_eq_one (q j) with h | h <;> simp [h]
  have h0 : u₀ ∈ piBaseGrading q 0 := fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have h1 : u₁ ∈ piBaseGrading q 1 := fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj
  suffices h : proj (piBaseGrading q) i u = fun j ↦ if q j = i then u j else 0 from congrFun h k
  conv_lhs => rw [← hu]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

private theorem mem_piBase11_zero_iff {u : Fin 2 → ℝ} : u ∈ piBaseGrading piPar11 0 ↔ u 1 = 0 :=
  ⟨fun h ↦ h 1 (by decide), fun h1 k hk ↦ by rcases fin2P_cases k with rfl | rfl <;> simp_all⟩
private theorem mem_piBase11_one_iff {u : Fin 2 → ℝ} : u ∈ piBaseGrading piPar11 1 ↔ u 0 = 0 :=
  ⟨fun h ↦ h 0 (by decide), fun h0 k hk ↦ by rcases fin2P_cases k with rfl | rfl <;> simp_all⟩
private theorem mem_piBase20_zero (u : Fin 2 → ℝ) : u ∈ piBaseGrading piPar20 0 :=
  fun k hk ↦ by rcases fin2P_cases k with rfl | rfl <;> simp at hk
private theorem mem_piBase20_one_iff {u : Fin 2 → ℝ} : u ∈ piBaseGrading piPar20 1 ↔ u = 0 :=
  ⟨fun h ↦ funext fun k ↦ h k (by rcases fin2P_cases k with rfl | rfl <;> decide),
    fun h k _ ↦ by simp [h]⟩
private theorem mem_piBase02_zero_iff {u : Fin 2 → ℝ} : u ∈ piBaseGrading piPar02 0 ↔ u = 0 :=
  ⟨fun h ↦ funext fun k ↦ h k (by rcases fin2P_cases k with rfl | rfl <;> decide),
    fun h k _ ↦ by simp [h]⟩
private theorem mem_piBase02_one (u : Fin 2 → ℝ) : u ∈ piBaseGrading piPar02 1 :=
  fun k hk ↦ by rcases fin2P_cases k with rfl | rfl <;> simp at hk

/-- Explicit dual functional `a • u₀* + b • u₁*` on `Fin 2 → ℝ`. -/
def dual2P (a b : ℝ) : Module.Dual ℝ (Fin 2 → ℝ) :=
  a • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
  b • LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1

@[simp] theorem dual2P_apply (a b : ℝ) (v : Fin 2 → ℝ) :
    dual2P a b v = a * v 0 + b * v 1 := by
  simp [dual2P]

private theorem dual_eq_dual2P (ξ : Module.Dual ℝ (Fin 2 → ℝ)) :
    ξ = dual2P (ξ (vec2P 1 0)) (ξ (vec2P 0 1)) := by
  refine LinearMap.ext fun v ↦ ?_
  have hv : v = v 0 • vec2P 1 0 + v 1 • vec2P 0 1 := funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul, dual2P_apply]; ring

private theorem dual2P_mem_piDual11_zero_iff {a b : ℝ} :
    dual2P a b ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar11) 0 ↔ a = 0 := by
  rw [LieSuperalgebra.mem_piDualGrading_iff, zero_add, LieSuperalgebra.isHomogeneousDual_iff]
  constructor
  · intro h; simpa [dual2P_apply] using h 0 (vec2P 1 0) (mem_piBase11_zero_iff.mpr rfl) (by decide)
  · rintro rfl j v hv hj; rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [dual2P_apply, mem_piBase11_zero_iff.mp hv]
    · exact absurd rfl hj

private theorem dual2P_mem_piDual11_one_iff {a b : ℝ} :
    dual2P a b ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar11) 1 ↔ b = 0 := by
  rw [LieSuperalgebra.mem_piDualGrading_iff, zmod2P_one_add_one,
    LieSuperalgebra.isHomogeneousDual_iff]
  constructor
  · intro h; simpa [dual2P_apply] using h 1 (vec2P 0 1) (mem_piBase11_one_iff.mpr rfl) (by decide)
  · rintro rfl j v hv hj; rcases eq_zero_or_eq_one j with rfl | rfl
    · exact absurd rfl hj
    · simp [dual2P_apply, mem_piBase11_one_iff.mp hv]

private theorem dual2P_mem_piDual20_zero_iff {a b : ℝ} :
    dual2P a b ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar20) 0 ↔ a = 0 ∧ b = 0 := by
  rw [LieSuperalgebra.mem_piDualGrading_iff, zero_add, LieSuperalgebra.isHomogeneousDual_iff]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩ _ _ _ _; simp [dual2P_apply]⟩
  have h0 := h 0 (vec2P 1 0) (mem_piBase20_zero _) (by decide)
  have h1 := h 0 (vec2P 0 1) (mem_piBase20_zero _) (by decide)
  simp only [dual2P_apply, vec2P_zero, vec2P_one] at h0 h1; exact ⟨by linarith, by linarith⟩

private theorem dual2P_mem_piDual20_one (a b : ℝ) :
    dual2P a b ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar20) 1 := by
  rw [LieSuperalgebra.mem_piDualGrading_iff, zmod2P_one_add_one,
    LieSuperalgebra.isHomogeneousDual_iff]
  intro j v hv hj; rcases eq_zero_or_eq_one j with rfl | rfl
  · exact absurd rfl hj
  · rw [mem_piBase20_one_iff.mp hv, map_zero]

private theorem dual2P_mem_piDual02_zero (a b : ℝ) :
    dual2P a b ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar02) 0 := by
  rw [LieSuperalgebra.mem_piDualGrading_iff, zero_add, LieSuperalgebra.isHomogeneousDual_iff]
  intro j v hv hj; rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [mem_piBase02_zero_iff.mp hv, map_zero]
  · exact absurd rfl hj

private theorem dual2P_mem_piDual02_one_iff {a b : ℝ} :
    dual2P a b ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar02) 1 ↔ a = 0 ∧ b = 0 := by
  rw [LieSuperalgebra.mem_piDualGrading_iff, zmod2P_one_add_one,
    LieSuperalgebra.isHomogeneousDual_iff]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩ _ _ _ _; simp [dual2P_apply]⟩
  have h0 := h 1 (vec2P 1 0) (mem_piBase02_one _) (by decide)
  have h1 := h 1 (vec2P 0 1) (mem_piBase02_one _) (by decide)
  simp only [dual2P_apply, vec2P_zero, vec2P_one] at h0 h1; exact ⟨by linarith, by linarith⟩

private theorem piTStarForm_dual2P_apply (q : Fin 2 → ZMod 2) (u v : Fin 2 → ℝ)
    (p₁ q₁ p₂ q₂ : ℝ) :
    LieSuperalgebra.piTStarForm (piBaseGrading q) (u, dual2P p₁ q₁) (v, dual2P p₂ q₂) =
      (p₁ * v 0 + q₁ * v 1) - (p₂ * u 0 + q₂ * u 1) := by
  rw [LieSuperalgebra.piTStarForm_apply, dual2P_apply, dual2P_apply]

private theorem piTStar_bracket_decomp (q : Fin 2 → ZMod 2) [LieSuperalgebra ℝ (piBaseGrading q)]
    (conn : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (β : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 2 → ℝ))
    (hconn : LieSuperalgebra.IsConnection (piBaseGrading q) conn)
    (hflat : LieSuperalgebra.IsFlat (piBaseGrading q) conn)
    (hcoc : LieSuperalgebra.IsSuperTwoCocycle (piBaseGrading q)
      (LieSuperalgebra.piDualGrading (piBaseGrading q))
      (LieSuperalgebra.piDualConnRep (piBaseGrading q) conn) β)
    {x x₀ x₁ y y₀ y₁ : (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ)} (hx : x = x₀ + x₁)
    (hy : y = y₀ + y₁) (hx0 : x₀ ∈ LieSuperalgebra.piTStarGrading (piBaseGrading q) 0)
    (hx1 : x₁ ∈ LieSuperalgebra.piTStarGrading (piBaseGrading q) 1)
    (hy0 : y₀ ∈ LieSuperalgebra.piTStarGrading (piBaseGrading q) 0)
    (hy1 : y₁ ∈ LieSuperalgebra.piTStarGrading (piBaseGrading q) 1) :
    let br := LieSuperalgebra.bracket (piBaseGrading q)
    let rep := LieSuperalgebra.piDualConnRep (piBaseGrading q) conn
    (LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading q) conn β hconn hflat hcoc).bracket x y =
      ((br x₀.1 y₀.1, rep x₀.1 y₀.2 - koszulSign 0 0 • rep y₀.1 x₀.2 + β x₀.1 y₀.1) +
        (br x₁.1 y₀.1, rep x₁.1 y₀.2 - koszulSign 1 0 • rep y₀.1 x₁.2 + β x₁.1 y₀.1)) +
      ((br x₀.1 y₁.1, rep x₀.1 y₁.2 - koszulSign 0 1 • rep y₁.1 x₀.2 + β x₀.1 y₁.1) +
        (br x₁.1 y₁.1, rep x₁.1 y₁.2 - koszulSign 1 1 • rep y₁.1 x₁.2 + β x₁.1 y₁.1)) := by
  rw [hx, hy]; simp only [map_add, LinearMap.add_apply]
  rw [LieSuperalgebra.piTStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx0 hy0,
    LieSuperalgebra.piTStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx0 hy1,
    LieSuperalgebra.piTStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx1 hy0,
    LieSuperalgebra.piTStarLieSuperalgebra_bracket_apply_of_mem _ _ _ _ _ _ hx1 hy1]

private theorem map_span_pair_eq_range_inrP
    (e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ))
    (a₁ a₂ : Fin 4 → ℝ) (h1 : (e a₁).1 = 0) (h2 : (e a₂).1 = 0)
    (hspan : ∀ ξ : Module.Dual ℝ (Fin 2 → ℝ), ∃ c₁ c₂ : ℝ, c₁ • e a₁ + c₂ • e a₂ = (0, ξ)) :
    Submodule.map e.toLinearMap (Submodule.span ℝ {a₁, a₂}) =
      LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) := by
  ext ⟨u, ξ⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inr_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, hxe⟩; rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨c₁, c₂, rfl⟩
    refine ⟨ξ, Prod.ext ?_ rfl⟩; have hfst := congrArg Prod.fst hxe
    simp only [map_add, map_smul, Prod.fst_add, Prod.smul_fst, h1, h2, smul_zero, add_zero] at hfst
    exact hfst
  · rintro ⟨η, hη⟩; cases hη; rcases hspan ξ with ⟨c₁, c₂, hc⟩
    exact ⟨c₁ • a₁ + c₂ • a₂, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩, by simp [hc]⟩

private theorem map_span_pair_eq_range_inlP
    (e : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ))
    (n₁ n₂ : Fin 4 → ℝ) (h1 : (e n₁).2 = 0) (h2 : (e n₂).2 = 0)
    (hspan : ∀ u : Fin 2 → ℝ, ∃ c₁ c₂ : ℝ, c₁ • e n₁ + c₂ • e n₂ = (u, 0)) :
    Submodule.map e.toLinearMap (Submodule.span ℝ {n₁, n₂}) =
      LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) := by
  ext ⟨u, ξ⟩
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.inl_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, hxe⟩; rw [Submodule.mem_span_pair] at hx; rcases hx with ⟨c₁, c₂, rfl⟩
    refine ⟨u, Prod.ext rfl ?_⟩; have hsnd := congrArg Prod.snd hxe
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, h1, h2, smul_zero, add_zero] at hsnd
    exact hsnd
  · rintro ⟨v, hv⟩; cases hv; rcases hspan u with ⟨c₁, c₂, hc⟩
    exact ⟨c₁ • n₁ + c₂ • n₂, Submodule.mem_span_pair.mpr ⟨c₁, c₂, rfl⟩, by simp [hc]⟩

/-! ### Reusable `(1|1)` and `(2|0)` base algebras, connections, and equivalences -/

private def mkBilin2P (a00 a01 a10 a11 b00 b01 b10 b11 : ℝ) :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ vec2P
      (a00 * u 0 * v 0 + a01 * u 0 * v 1 + a10 * u 1 * v 0 + a11 * u 1 * v 1)
      (b00 * u 0 * v 0 + b01 * u 0 * v 1 + b10 * u 1 * v 0 + b11 * u 1 * v 1))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [Pi.add_apply, vec2P_zero, vec2P_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, vec2P_zero, vec2P_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [Pi.add_apply, vec2P_zero, vec2P_one]; ring))
    (fun _ _ _ ↦ funext fun k ↦ by
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [Pi.smul_apply, smul_eq_mul, vec2P_zero, vec2P_one]; ring))

/-- General `(1|1)` base Lie superalgebra `[u₀, u₁] = lam u₁`, `[u₁, u₁] = μ u₀` (`lam * μ = 0`). -/
@[instance_reducible]
def lsa11P (lam μ : ℝ) (h : lam * μ = 0) : LieSuperalgebra ℝ (piBaseGrading piPar11) where
  bracket := mkBilin2P 0 0 0 μ 0 lam (-lam) 0
  bracket_mem_grading := fun {i j u v} hu hv ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [zero_add, add_zero, zmod2P_one_add_one, mem_piBase11_zero_iff,
        mem_piBase11_one_iff] at hu hv ⊢ <;>
      (simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one, hu, hv]; ring)
  bracket_skew := fun {i j u v} hu hv ↦ by
    funext k; rw [Pi.neg_apply, Pi.smul_apply, koszulSign_zsmul_realP]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_piBase11_zero_iff, mem_piBase11_one_iff] at hu hv <;>
      rcases fin2P_cases k with rfl | rfl <;>
      (simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one,
        ks00P, ks01P, ks10P, ks11P, hu, hv]; ring)
  bracket_jacobi := fun {i j u v} w hu hv ↦ by
    funext k; rw [Pi.add_apply, Pi.smul_apply, koszulSign_zsmul_realP]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_piBase11_zero_iff, mem_piBase11_one_iff] at hu hv <;>
      rcases fin2P_cases k with rfl | rfl <;>
      simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one,
        ks00P, ks01P, ks10P, ks11P, hu, hv]
    · ring
    · ring
    · calc _ = (lam * μ) * (u 0 * v 1 * w 1) * 0 := by ring
        _ = (lam * μ) * (u 0 * v 1 * w 1) * 2 := by rw [h]; ring
        _ = _ := by ring
    · ring
    · calc _ = (lam * μ) * (u 1 * v 0 * w 1) := by ring
        _ = (lam * μ) * (-(u 1 * v 0 * w 1)) := by rw [h]; ring
        _ = _ := by ring
    · ring
    · calc _ = -(lam * μ) * (u 1 * v 1 * w 0) := by ring
        _ = (lam * μ) * (u 1 * v 1 * w 0) := by rw [h]; ring
        _ = _ := by ring
    · calc _ = (lam * μ) * (-(u 1 * v 1 * w 1)) := by ring
        _ = (lam * μ) * (u 1 * v 1 * w 1 * 2) := by rw [h]; ring
        _ = _ := by ring

@[simp] theorem lsa11P_bracket_apply (lam μ : ℝ) (h : lam * μ = 0) (u v : Fin 2 → ℝ) :
    (lsa11P lam μ h).bracket u v = vec2P (μ * u 1 * v 1) (lam * (u 0 * v 1 - u 1 * v 0)) := by
  funext k; change mkBilin2P 0 0 0 μ 0 lam (-lam) 0 u v k = _
  rcases fin2P_cases k with rfl | rfl <;>
    (simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one]; ring)

/-- General even connection on `(Fin 2 → ℝ, piBaseGrading piPar11)`. -/
def conn11P (a b c d : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkBilin2P a 0 0 d 0 b c 0

@[simp] theorem conn11P_apply (a b c d : ℝ) (u v : Fin 2 → ℝ) :
    conn11P a b c d u v = vec2P (a * u 0 * v 0 + d * u 1 * v 1) (b * u 0 * v 1 + c * u 1 * v 0) :=
  funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;>
    (simp only [conn11P, mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one]; ring)

private theorem isTorsionFreeFlat_conn11P {lam μ a b c d : ℝ} (h : lam * μ = 0)
    (ht1 : b - c = lam) (ht2 : 2 * d = μ)
    (hf1 : b * c - c * a = lam * c) (hf2 : a * d - d * b = lam * d)
    (hf3 : 2 * d * c = μ * a) (hf4 : 2 * c * d = μ * b) :
    let _ := lsa11P lam μ h
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11) (conn11P a b c d) := by
  let _ := lsa11P lam μ h
  rw [LieSuperalgebra.isTorsionFreeFlat_iff, LieSuperalgebra.isConnection_iff,
    LieSuperalgebra.isTorsionFree_iff, LieSuperalgebra.isFlat_iff]
  refine ⟨fun i j u v hu hv ↦ ?_, fun i j u v hu hv ↦ ?_, fun i j u v w hu hv ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [zero_add, add_zero, zmod2P_one_add_one, mem_piBase11_zero_iff,
        mem_piBase11_one_iff] at hu hv ⊢ <;>
      simp [conn11P_apply, hu, hv]
  · funext k; rw [Pi.sub_apply, Pi.smul_apply, koszulSign_zsmul_realP]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_piBase11_zero_iff, mem_piBase11_one_iff] at hu hv <;>
      rcases fin2P_cases k with rfl | rfl
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_zero, ks00P, hu, hv]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_one, ks00P, hu, hv]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_zero, ks01P, hu, hv]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_one, ks01P, hu, hv]; rw [← ht1]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_zero, ks10P, hu, hv]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_one, ks10P, hu, hv]; rw [← ht1]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_zero, ks11P, hu, hv]; rw [← ht2]; ring
    · simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_one, ks11P, hu, hv]; ring
  · funext k; rw [Pi.sub_apply, Pi.smul_apply, koszulSign_zsmul_realP]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp only [mem_piBase11_zero_iff, mem_piBase11_one_iff] at hu hv <;>
      rcases fin2P_cases k with rfl | rfl <;>
      simp only [conn11P_apply, lsa11P_bracket_apply, vec2P_zero, vec2P_one,
        ks00P, ks01P, ks10P, ks11P, hu, hv]
    · ring
    · ring
    · linear_combination (u 0 * v 1 * w 1) * hf2
    · linear_combination (u 0 * v 1 * w 0) * hf1
    · linear_combination -(u 1 * v 0 * w 1) * hf2
    · linear_combination -(u 1 * v 0 * w 0) * hf1
    · linear_combination (u 1 * v 1 * w 0) * hf3
    · linear_combination (u 1 * v 1 * w 1) * hf4

private theorem piDualConnRep_conn11P_apply (a b c d : ℝ) (u : Fin 2 → ℝ) (p q : ℝ)
    (v : Fin 2 → ℝ) :
    LieSuperalgebra.piDualConnRep (piBaseGrading piPar11) (conn11P a b c d) u (dual2P p q) v =
      (-a * p * u 0 - c * q * u 1) * v 0 + (-b * q * u 0 + d * p * u 1) * v 1 := by
  rw [LieSuperalgebra.piDualConnRep_apply, LieSuperalgebra.parityInvolution_piDualGrading_apply,
    LieSuperalgebra.parityInvolution_dualGrading_apply]
  have hp0 : proj (piBaseGrading piPar11) 0 u = vec2P (u 0) 0 := funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl <;> simp [proj_piBase_apply]
  have hp1 : proj (piBaseGrading piPar11) 1 u = vec2P 0 (u 1) := funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl <;> simp [proj_piBase_apply]
  have hpi : ∀ z : Fin 2 → ℝ, parityInvolution (piBaseGrading piPar11) z = vec2P (z 0) (-z 1) :=
    fun z ↦ funext fun k ↦ by
      rw [parityInvolution_apply, Pi.sub_apply]
      rcases fin2P_cases k with rfl | rfl <;> simp [proj_piBase_apply]
  rw [hp0, hp1, hpi]; simp only [conn11P_apply, dual2P_apply, vec2P_zero, vec2P_one]; ring

private theorem piTStar11_bracket_zero_apply {lam μ a b c d : ℝ} (h : lam * μ = 0)
    (htf : let _ := lsa11P lam μ h; LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11)
      (conn11P a b c d))
    (u v : Fin 2 → ℝ) (p₁ q₁ p₂ q₂ : ℝ) :
    let _ := lsa11P lam μ h
    (LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) (conn11P a b c d) 0
      htf.isConnection htf.isFlat
      (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)).bracket
      (u, dual2P p₁ q₁) (v, dual2P p₂ q₂) =
      (vec2P (μ * u 1 * v 1) (lam * (u 0 * v 1 - u 1 * v 0)),
        dual2P
          (-a * (u 0 * p₂ - v 0 * p₁) - c * (u 1 * q₂ - v 1 * q₁))
          (-b * (u 0 * q₂ - v 0 * q₁) + d * (u 1 * p₂ + v 1 * p₁))) := by
  let _ := lsa11P lam μ h
  have hdec : ∀ (z : Fin 2 → ℝ) (p q : ℝ), (z, dual2P p q) =
      (vec2P (z 0) 0, dual2P 0 q) + (vec2P 0 (z 1), dual2P p 0) := fun z p q ↦
    Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
      (LinearMap.ext fun _ ↦ by simp only [Prod.snd_add, LinearMap.add_apply, dual2P_apply]; ring)
  rw [piTStar_bracket_decomp piPar11 (conn11P a b c d) 0 htf.isConnection htf.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _) (hdec u p₁ q₁) (hdec v p₂ q₂)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr
      ⟨mem_piBase11_zero_iff.mpr rfl, dual2P_mem_piDual11_zero_iff.mpr rfl⟩)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr
      ⟨mem_piBase11_one_iff.mpr rfl, dual2P_mem_piDual11_one_iff.mpr rfl⟩)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr
      ⟨mem_piBase11_zero_iff.mpr rfl, dual2P_mem_piDual11_zero_iff.mpr rfl⟩)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr
      ⟨mem_piBase11_one_iff.mpr rfl, dual2P_mem_piDual11_one_iff.mpr rfl⟩)]
  refine Prod.ext (funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl <;>
      (simp only [Prod.fst_add, Pi.add_apply, lsa11P_bracket_apply, vec2P_zero, vec2P_one]; ring))
    (LinearMap.ext fun w ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.zero_apply, koszulSign_zsmul_realP, ks00P, ks01P, ks10P, ks11P,
        piDualConnRep_conn11P_apply, vec2P_zero, vec2P_one, dual2P_apply]; ring)

/-- Scaled `(1|1)` equivalence `e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, b u₁*)`, `e₃ ↦ (0, a u₀*)`,
`e₄ ↦ (u₁, 0)` for `a ≠ 0` and `b ≠ 0`. -/
def mkDiagIsoP11 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2P (x 0) (x 3), dual2P (a * x 2) (b * x 1))
  map_add' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2P_apply]; ring)
  map_smul' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2P_apply]; ring)
  invFun y := vec4 (y.1 0) (b⁻¹ * y.2 (vec2P 0 1)) (a⁻¹ * y.2 (vec2P 1 0)) (y.1 1)
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl
    · simp
    · simp only [vec4_one, dual2P_apply, vec2P_zero, vec2P_one]; field_simp [hb]; ring
    · simp only [vec4_two, dual2P_apply, vec2P_zero, vec2P_one]; field_simp [ha]; ring
    · simp
  right_inv y := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2P y.2]
      simp only [vec4_one, vec4_two, dual2P_apply]; field_simp [ha, hb])

private theorem mkDiagIsoP11_grading (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (i : ZMod 2) (x : Fin 4 → ℝ) :
    x ∈ grading22 i ↔
      mkDiagIsoP11 a b ha hb x ∈ LieSuperalgebra.piTStarGrading (piBaseGrading piPar11) i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_piTStarGrading_iff]
    change (x 2 = 0 ∧ x 3 = 0) ↔ vec2P (x 0) (x 3) ∈ piBaseGrading piPar11 0 ∧
      dual2P (a * x 2) (b * x 1) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar11) 0
    rw [mem_piBase11_zero_iff, dual2P_mem_piDual11_zero_iff, vec2P_one]
    exact ⟨fun ⟨h2, h3⟩ ↦ ⟨h3, by simp [h2]⟩,
      fun ⟨h3, h2⟩ ↦ ⟨(mul_eq_zero.mp h2).resolve_left ha, h3⟩⟩
  · rw [mem_grading22_one_iff, LieSuperalgebra.mem_piTStarGrading_iff]
    change (x 0 = 0 ∧ x 1 = 0) ↔ vec2P (x 0) (x 3) ∈ piBaseGrading piPar11 1 ∧
      dual2P (a * x 2) (b * x 1) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar11) 1
    rw [mem_piBase11_one_iff, dual2P_mem_piDual11_one_iff, vec2P_zero]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by simp [h1]⟩,
      fun ⟨h0, h1⟩ ↦ ⟨h0, (mul_eq_zero.mp h1).resolve_left hb⟩⟩

private theorem mkDiagIsoP11_map_inr (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Submodule.map (mkDiagIsoP11 a b ha hb).toLinearMap (Submodule.span ℝ {e2, e3}) =
      LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) :=
  map_span_pair_eq_range_inrP (mkDiagIsoP11 a b ha hb) e2 e3
    (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [mkDiagIsoP11])
    (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [mkDiagIsoP11])
    fun ξ ↦ ⟨b⁻¹ * ξ (vec2P 0 1), a⁻¹ * ξ (vec2P 1 0), Prod.ext
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [mkDiagIsoP11])
      (LinearMap.ext fun w ↦ by
        conv_rhs => rw [dual_eq_dual2P ξ]
        simp only [mkDiagIsoP11, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          e2_apply, e3_apply, dual2P_apply]
        norm_num; field_simp [ha, hb]; ring)⟩

private theorem mkDiagIsoP11_map_inl (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    Submodule.map (mkDiagIsoP11 a b ha hb).toLinearMap (Submodule.span ℝ {e1, e4}) =
      LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) :=
  map_span_pair_eq_range_inlP (mkDiagIsoP11 a b ha hb) e1 e4
    (LinearMap.ext fun w ↦ by simp [mkDiagIsoP11, dual2P_apply])
    (LinearMap.ext fun w ↦ by simp [mkDiagIsoP11, dual2P_apply])
    fun u ↦ ⟨u 0, u 1, Prod.ext
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [mkDiagIsoP11])
      (LinearMap.ext fun w ↦ by simp [mkDiagIsoP11, dual2P_apply])⟩

private theorem mkPiTStarIso11 (L : LieSuperalgebra ℝ grading22)
    (ω : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    {lam μ a b c d : ℝ} (h : lam * μ = 0)
    (htf : let _ := lsa11P lam μ h; LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11)
      (conn11P a b c d))
    (s₁ s₂ : ℝ) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h0 : ∀ x y, L.bracket x y 0 = μ * x 3 * y 3)
    (h3 : ∀ x y, L.bracket x y 3 = lam * (x 0 * y 3 - x 3 * y 0))
    (h2 : ∀ x y, s₁ * L.bracket x y 2 =
      -a * (x 0 * (s₁ * y 2) - y 0 * (s₁ * x 2)) - c * (x 3 * (s₂ * y 1) - y 3 * (s₂ * x 1)))
    (h1 : ∀ x y, s₂ * L.bracket x y 1 =
      -b * (x 0 * (s₂ * y 1) - y 0 * (s₂ * x 1)) + d * (x 3 * (s₁ * y 2) + y 3 * (s₁ * x 2)))
    (hω : ∀ x y, LieSuperalgebra.piTStarForm (piBaseGrading piPar11)
      (vec2P (x 0) (x 3), dual2P (s₁ * x 2) (s₂ * x 1))
      (vec2P (y 0) (y 3), dual2P (s₁ * y 2) (s₂ * y 1)) = ω x y) :
    let _ := L
    let _ := lsa11P lam μ h
    let _ := LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) (conn11P a b c d) 0
      htf.isConnection htf.isFlat (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11))
      ω (LieSuperalgebra.piTStarForm (piBaseGrading piPar11))
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (mkDiagIsoP11 s₁ s₂ hs₁ hs₂) := by
  let _ := L; let _ := lsa11P lam μ h
  let _ := LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) (conn11P a b c d) 0
    htf.isConnection htf.isFlat (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨mkDiagIsoP11_grading s₁ s₂ hs₁ hs₂, fun x y ↦ ?_⟩, hω,
    mkDiagIsoP11_map_inr s₁ s₂ hs₁ hs₂, mkDiagIsoP11_map_inl s₁ s₂ hs₁ hs₂⟩
  change mkDiagIsoP11 s₁ s₂ hs₁ hs₂ (L.bracket x y) =
    (LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) (conn11P a b c d) 0
      htf.isConnection htf.isFlat (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)).bracket
      (vec2P (x 0) (x 3), dual2P (s₁ * x 2) (s₂ * x 1))
      (vec2P (y 0) (y 3), dual2P (s₁ * y 2) (s₂ * y 1))
  rw [piTStar11_bracket_zero_apply h htf]
  refine Prod.ext (funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl
    · simp only [mkDiagIsoP11, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vec2P_zero, vec2P_one, h0]
    · simp only [mkDiagIsoP11, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vec2P_zero, vec2P_one, h3])
    (LinearMap.ext fun w ↦ by
      simp only [mkDiagIsoP11, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vec2P_zero, vec2P_one, dual2P_apply, h2, h1])

/-- Purely even `(2|0)` base Lie superalgebra with `[u₀, u₁] = lam u₁`. -/
@[instance_reducible]
def lsa20P (lam : ℝ) : LieSuperalgebra ℝ (piBaseGrading piPar20) where
  bracket := mkBilin2P 0 0 0 0 0 lam (-lam) 0
  bracket_mem_grading := fun {i j u v} hu hv ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add]; exact mem_piBase20_zero _
    · rw [mem_piBase20_one_iff.mp hv, map_zero]; exact zero_mem _
    · rw [mem_piBase20_one_iff.mp hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
    · rw [mem_piBase20_one_iff.mp hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
  bracket_skew := fun {i j u v} hu hv ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · funext k; rw [Pi.neg_apply, Pi.smul_apply, koszulSign_zsmul_realP]
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one, ks00P]; ring)
    · rw [mem_piBase20_one_iff.mp hv]; simp
    · rw [mem_piBase20_one_iff.mp hu]; simp
    · rw [mem_piBase20_one_iff.mp hu]; simp
  bracket_jacobi := fun {i j u v} w hu hv ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · funext k; rw [Pi.add_apply, Pi.smul_apply, koszulSign_zsmul_realP]
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one, ks00P]; ring)
    · rw [mem_piBase20_one_iff.mp hv]; simp
    · rw [mem_piBase20_one_iff.mp hu]; simp
    · rw [mem_piBase20_one_iff.mp hu]; simp

@[simp] theorem lsa20P_bracket_apply (lam : ℝ) (u v : Fin 2 → ℝ) :
    (lsa20P lam).bracket u v = vec2P 0 (lam * (u 0 * v 1 - u 1 * v 0)) := funext fun k ↦ by
  change mkBilin2P 0 0 0 0 0 lam (-lam) 0 u v k = _
  rcases fin2P_cases k with rfl | rfl <;>
    (simp only [mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one]; ring)

/-- Connection on `(Fin 2 → ℝ, piBaseGrading piPar20)`:
`∇ u₀ u₀ = a00 u₀ + b00 u₁`, `∇ u₀ u₁ = b01 u₁`, `∇ u₁ u₀ = b10 u₁`, `∇ u₁ u₁ = a11 u₀`. -/
def conn20P (a00 b00 b01 b10 a11 : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  mkBilin2P a00 0 0 a11 b00 b01 b10 0

@[simp] theorem conn20P_apply (a00 b00 b01 b10 a11 : ℝ) (u v : Fin 2 → ℝ) :
    conn20P a00 b00 b01 b10 a11 u v =
      vec2P (a00 * u 0 * v 0 + a11 * u 1 * v 1)
        (b00 * u 0 * v 0 + b01 * u 0 * v 1 + b10 * u 1 * v 0) := funext fun k ↦ by
  rcases fin2P_cases k with rfl | rfl <;>
    (simp only [conn20P, mkBilin2P, LinearMap.mk₂_apply, vec2P_zero, vec2P_one]; ring)

private theorem isTorsionFreeFlat_conn20P {lam a00 b00 b01 b10 a11 : ℝ}
    (ht : b01 - b10 = lam) (hf1 : a11 * b00 = 0) (hf2 : a00 * a11 - a11 * b01 = lam * a11)
    (hf3 : b01 * b10 - b10 * a00 = lam * b10) :
    let _ := lsa20P lam
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20) (conn20P a00 b00 b01 b10 a11) := by
  let _ := lsa20P lam
  rw [LieSuperalgebra.isTorsionFreeFlat_iff, LieSuperalgebra.isConnection_iff,
    LieSuperalgebra.isTorsionFree_iff, LieSuperalgebra.isFlat_iff]
  refine ⟨fun i j u v hu hv ↦ ?_, fun i j u v hu hv ↦ ?_, fun i j u v w hu hv ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [zero_add]; exact mem_piBase20_zero _
    · rw [mem_piBase20_one_iff.mp hv, map_zero]; exact zero_mem _
    · rw [mem_piBase20_one_iff.mp hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
    · rw [mem_piBase20_one_iff.mp hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · funext k; rw [Pi.sub_apply, Pi.smul_apply, koszulSign_zsmul_realP]
      rcases fin2P_cases k with rfl | rfl
      · simp only [conn20P_apply, lsa20P_bracket_apply, vec2P_zero, ks00P]; ring
      · simp only [conn20P_apply, lsa20P_bracket_apply, vec2P_one, ks00P]; rw [← ht]; ring
    · rw [mem_piBase20_one_iff.mp hv]; simp [vec2P_zero_zero]
    · rw [mem_piBase20_one_iff.mp hu]; simp [vec2P_zero_zero]
    · rw [mem_piBase20_one_iff.mp hu]; simp [vec2P_zero_zero]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · funext k; rw [Pi.sub_apply, Pi.smul_apply, koszulSign_zsmul_realP]
      rcases fin2P_cases k with rfl | rfl
      · simp only [conn20P_apply, lsa20P_bracket_apply, vec2P_zero, vec2P_one, ks00P]
        linear_combination ((u 1 * v 0 - u 0 * v 1) * w 0) * hf1 +
          ((u 0 * v 1 - u 1 * v 0) * w 1) * hf2
      · simp only [conn20P_apply, lsa20P_bracket_apply, vec2P_zero, vec2P_one, ks00P]
        linear_combination ((u 0 * v 1 - v 0 * u 1) * w 1) * hf1 +
          ((u 0 * v 1 - u 1 * v 0) * w 0) * hf3
    · rw [mem_piBase20_one_iff.mp hv]; simp [vec2P_zero_zero]
    · rw [mem_piBase20_one_iff.mp hu]; simp [vec2P_zero_zero]
    · rw [mem_piBase20_one_iff.mp hu]; simp [vec2P_zero_zero]

private theorem piTStar20_bracket_zero_apply {lam a00 b00 b01 b10 a11 : ℝ}
    (htf : let _ := lsa20P lam; LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20)
      (conn20P a00 b00 b01 b10 a11))
    (u v : Fin 2 → ℝ) (p₁ q₁ p₂ q₂ : ℝ) :
    let _ := lsa20P lam
    (LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20)
      (conn20P a00 b00 b01 b10 a11) 0 htf.isConnection htf.isFlat
      (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)).bracket
      (u, dual2P p₁ q₁) (v, dual2P p₂ q₂) =
      (vec2P 0 (lam * (u 0 * v 1 - u 1 * v 0)),
        dual2P
          (-(p₂ * (a00 * u 0) + q₂ * (b00 * u 0 + b10 * u 1)) +
            (p₁ * (a00 * v 0) + q₁ * (b00 * v 0 + b10 * v 1)))
          (-(p₂ * (a11 * u 1) + q₂ * (b01 * u 0)) +
            (p₁ * (a11 * v 1) + q₁ * (b01 * v 0)))) := by
  let _ := lsa20P lam
  rw [piTStar_bracket_decomp piPar20 (conn20P a00 b00 b01 b10 a11) 0 htf.isConnection htf.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)
    (x₀ := (u, 0)) (x₁ := (0, dual2P p₁ q₁)) (y₀ := (v, 0)) (y₁ := (0, dual2P p₂ q₂))
    (Prod.ext (by simp) (by simp)) (Prod.ext (by simp) (by simp))
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨mem_piBase20_zero u, zero_mem _⟩)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨zero_mem _, dual2P_mem_piDual20_one p₁ q₁⟩)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨mem_piBase20_zero v, zero_mem _⟩)
    (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨zero_mem _, dual2P_mem_piDual20_one p₂ q₂⟩)]
  refine Prod.ext (funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl <;>
      (simp only [Prod.fst_add, Pi.add_apply, lsa20P_bracket_apply, vec2P_zero, vec2P_one,
        Pi.zero_apply]; ring)) (LinearMap.ext fun w ↦ ?_)
  have hrep : ∀ (z : Fin 2 → ℝ) (p q : ℝ),
      LieSuperalgebra.piDualConnRep (piBaseGrading piPar20)
        (conn20P a00 b00 b01 b10 a11) z (dual2P p q) w =
        -(dual2P p q (conn20P a00 b00 b01 b10 a11 z w)) := fun z p q ↦ by
    rw [LieSuperalgebra.piDualConnRep_apply_of_mem _ _ w (mem_piBase20_zero z)
      (dual2P_mem_piDual20_one p q), koszulSign_zsmul_realP, ks01P]; ring
  simp only [Prod.snd_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, map_zero, koszulSign_zsmul_realP, ks00P, ks01P, ks10P, ks11P, hrep,
    conn20P_apply, dual2P_apply, vec2P_zero, vec2P_one]; ring

/-! ### 1. `D^5` (Section 4 item 1) -/

/-- Base `(1|1)` Lie superalgebra `[u₀, u₁] = u₁` for `D^5`. -/
@[instance_reducible]
def lsaBaseD5 : LieSuperalgebra ℝ (piBaseGrading piPar11) :=
  lsa11P 1 0 (by ring)

/-- Torsion-free flat connection on `lsaBaseD5`: `∇ u₀ u₀ = -u₀`, `∇ u₁ u₀ = -u₁`. -/
def connD5 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11P (-1) 0 (-1) 0

theorem isTorsionFreeFlat_connD5 :
    let _ := lsaBaseD5
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11) connD5 :=
  isTorsionFreeFlat_conn11P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `D^5`. -/
@[instance_reducible]
def piTStarLsaD5 : LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11)) :=
  let _ := lsaBaseD5
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) connD5 0
    isTorsionFreeFlat_connD5.isConnection isTorsionFreeFlat_connD5.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence `e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, -u₁*)`, `e₃ ↦ (0, u₀*)`, `e₄ ↦ (u₁, 0)` used for
`D^5`, `(D^{10}_0)^1` odd, and `(D^{10}_0)^2` odd. -/
def isoD5 : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) :=
  mkDiagIsoP11 1 (-1) one_ne_zero (by norm_num)

/-- Section 4 item 1: `D^5` with periplectic form `omegaD5` is strongly polarized QF-isomorphic
to the `Π T*`-extension of `(lsaBaseD5, connD5)` with `β = 0`. -/
theorem piTStarIso_D5 :
    let _ := lsaD5
    let _ := piTStarLsaD5
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11))
      omegaD5 (LieSuperalgebra.piTStarForm (piBaseGrading piPar11))
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD5 :=
  mkPiTStarIso11 lsaD5 omegaD5 (by ring) isTorsionFreeFlat_connD5 1 (-1) one_ne_zero (by norm_num)
    (fun _ _ ↦ by simp [lsaD5_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD5_bracket_apply, vec4_three]; ring)
    (fun _ _ ↦ by simp only [lsaD5_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD5_bracket_apply, vec4_one]; ring)
    (fun _ _ ↦ by
      rw [piTStarForm_dual2P_apply, omegaD5_apply]; simp only [vec2P_zero, vec2P_one]; ring)

/-! ### 2. `D^6` (Section 4 item 2, worked-out Lagrangian ideal and `Π T*`-extension) -/

/-- Section 4 item 2 (worked example): `span {e₃, e₄}` is a homogeneous Lagrangian ideal of
`(D^6, omegaD6)`. -/
theorem lagrangianIdeal_D6 :
    let _ := lsaD6
    LieSuperalgebra.IsLagrangianIdeal grading22 omegaD6 (Submodule.span ℝ {e3, e4}) := by
  let _ := lsaD6
  rw [LieSuperalgebra.isLagrangianIdeal_iff, LieSuperalgebra.isGradedIdeal_iff',
    LieSuperalgebra.isLagrangianSubmodule_iff]
  refine ⟨⟨fun i x hx ↦ ?_, fun x y hy ↦ ?_⟩, ?_⟩
  · rw [Submodule.mem_span_pair] at hx ⊢; rcases hx with ⟨c₃, c₄, rfl⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · refine ⟨0, 0, funext fun k ↦ ?_⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        (simp only [proj_coordGrading_apply, par22_zero, par22_one, par22_two, par22_three,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]; norm_num)
    · refine ⟨c₃, c₄, funext fun k ↦ ?_⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
        (simp only [proj_coordGrading_apply, par22_zero, par22_one, par22_two, par22_three,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]; norm_num)
  · rw [Submodule.mem_span_pair] at hy ⊢; rcases hy with ⟨c₃, c₄, rfl⟩
    refine ⟨x 0 * c₃ + x 1 * c₄, x 0 * c₄ - x 1 * c₃, funext fun k ↦ ?_⟩
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      (simp only [lsaD6_bracket_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        vec4_zero, vec4_one, vec4_two, vec4_three, e3_apply, e4_apply]; norm_num)
  · ext v; rw [LieSuperalgebra.mem_superOrtho_iff, Submodule.mem_span_pair]
    constructor
    · intro hv
      have h3 := hv e3 (Submodule.subset_span (by simp))
      have h4 := hv e4 (Submodule.subset_span (by simp))
      simp only [omegaD6_apply, e3_apply, e4_apply] at h3 h4; norm_num at h3 h4
      refine ⟨v 2, v 3, funext fun k ↦ ?_⟩
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]; norm_num; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]; norm_num; linarith
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]; norm_num
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]; norm_num
    · rintro ⟨c₃, c₄, rfl⟩ w hw
      rw [Submodule.mem_span_pair] at hw; rcases hw with ⟨d₃, d₄, rfl⟩
      simp only [omegaD6_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e3_apply, e4_apply]
      norm_num

/-- Abelian `(2|0)` base Lie superalgebra for `D^6`. -/
@[instance_reducible]
def lsaBaseD6 : LieSuperalgebra ℝ (piBaseGrading piPar20) := lsa20P 0

/-- Torsion-free flat connection on `lsaBaseD6`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = u₀`. -/
def connD6 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := conn20P (-1) 0 (-1) (-1) 1

theorem isTorsionFreeFlat_connD6 :
    let _ := lsaBaseD6
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20) connD6 :=
  isTorsionFreeFlat_conn20P (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `D^6`. -/
@[instance_reducible]
def piTStarLsaD6 : LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20)) :=
  let _ := lsaBaseD6
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20) connD6 0
    isTorsionFreeFlat_connD6.isConnection isTorsionFreeFlat_connD6.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `D^6`, `D^7_{p, -1}`, and `D^8_{-1}` with a `(2|0)`
`Π T*`-extension: `e₁ ↦ (u₀, 0)`, `e₂ ↦ (u₁, 0)`, `e₃ ↦ (0, u₀*)`, `e₄ ↦ (0, u₁*)`. -/
def isoPi20Std : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2P (x 0) (x 1), dual2P (x 2) (x 3))
  map_add' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2P_apply]; ring)
  map_smul' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2P_apply]; ring)
  invFun y := vec4 (y.1 0) (y.1 1) (y.2 (vec2P 1 0)) (y.2 (vec2P 0 1))
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [dual2P_apply]
  right_inv y := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2P y.2]
      simp only [vec4_two, vec4_three, dual2P_apply])

private theorem isoPi20Std_grading (i : ZMod 2) (x : Fin 4 → ℝ) :
    x ∈ grading22 i ↔ isoPi20Std x ∈ LieSuperalgebra.piTStarGrading (piBaseGrading piPar20) i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_piTStarGrading_iff]
    change (x 2 = 0 ∧ x 3 = 0) ↔ vec2P (x 0) (x 1) ∈ piBaseGrading piPar20 0 ∧
      dual2P (x 2) (x 3) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar20) 0
    rw [dual2P_mem_piDual20_zero_iff]
    exact ⟨fun h ↦ ⟨mem_piBase20_zero _, h⟩, fun h ↦ h.2⟩
  · rw [mem_grading22_one_iff, LieSuperalgebra.mem_piTStarGrading_iff]
    change (x 0 = 0 ∧ x 1 = 0) ↔ vec2P (x 0) (x 1) ∈ piBaseGrading piPar20 1 ∧
      dual2P (x 2) (x 3) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar20) 1
    rw [mem_piBase20_one_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [h0, h1],
        dual2P_mem_piDual20_one _ _⟩,
      fun ⟨h, _⟩ ↦ ⟨congrFun h 0, congrFun h 1⟩⟩

private theorem isoPi20Std_map_inr :
    Submodule.map isoPi20Std.toLinearMap (Submodule.span ℝ {e3, e4}) =
      LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) :=
  map_span_pair_eq_range_inrP isoPi20Std e3 e4
    (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoPi20Std])
    (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoPi20Std])
    fun ξ ↦ ⟨ξ (vec2P 1 0), ξ (vec2P 0 1), Prod.ext
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoPi20Std])
      (LinearMap.ext fun w ↦ by
        conv_rhs => rw [dual_eq_dual2P ξ]
        simp only [isoPi20Std, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          e3_apply, e4_apply, dual2P_apply]; norm_num)⟩

private theorem isoPi20Std_map_inl :
    Submodule.map isoPi20Std.toLinearMap (Submodule.span ℝ {e1, e2}) =
      LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))) :=
  map_span_pair_eq_range_inlP isoPi20Std e1 e2
    (LinearMap.ext fun w ↦ by simp [isoPi20Std, dual2P_apply])
    (LinearMap.ext fun w ↦ by simp [isoPi20Std, dual2P_apply])
    fun u ↦ ⟨u 0, u 1, Prod.ext
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoPi20Std])
      (LinearMap.ext fun w ↦ by simp [isoPi20Std, dual2P_apply])⟩

private theorem mkPiTStarIso20Std (L : LieSuperalgebra ℝ grading22)
    (ω : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ) {lam a00 b00 b01 b10 a11 : ℝ}
    (htf : let _ := lsa20P lam; LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20)
      (conn20P a00 b00 b01 b10 a11))
    (h0 : ∀ x y, L.bracket x y 0 = 0)
    (h1 : ∀ x y, L.bracket x y 1 = lam * (x 0 * y 1 - x 1 * y 0))
    (h2 : ∀ x y, L.bracket x y 2 =
      -(y 2 * (a00 * x 0) + y 3 * (b00 * x 0 + b10 * x 1)) +
        (x 2 * (a00 * y 0) + x 3 * (b00 * y 0 + b10 * y 1)))
    (h3 : ∀ x y, L.bracket x y 3 =
      -(y 2 * (a11 * x 1) + y 3 * (b01 * x 0)) +
        (x 2 * (a11 * y 1) + x 3 * (b01 * y 0)))
    (hω : ∀ x y, LieSuperalgebra.piTStarForm (piBaseGrading piPar20)
      (vec2P (x 0) (x 1), dual2P (x 2) (x 3)) (vec2P (y 0) (y 1), dual2P (y 2) (y 3)) = ω x y) :
    let _ := L
    let _ := lsa20P lam
    let _ := LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20)
      (conn20P a00 b00 b01 b10 a11) 0 htf.isConnection htf.isFlat
      (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20))
      ω (LieSuperalgebra.piTStarForm (piBaseGrading piPar20))
      (Submodule.span ℝ {e3, e4}) (Submodule.span ℝ {e1, e2})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoPi20Std := by
  let _ := L; let _ := lsa20P lam
  let _ := LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20)
    (conn20P a00 b00 b01 b10 a11) 0 htf.isConnection htf.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨isoPi20Std_grading, fun x y ↦ ?_⟩, hω, isoPi20Std_map_inr, isoPi20Std_map_inl⟩
  change isoPi20Std (L.bracket x y) =
    (LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20)
      (conn20P a00 b00 b01 b10 a11) 0 htf.isConnection htf.isFlat
      (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)).bracket
      (vec2P (x 0) (x 1), dual2P (x 2) (x 3)) (vec2P (y 0) (y 1), dual2P (y 2) (y 3))
  rw [piTStar20_bracket_zero_apply htf]
  refine Prod.ext (funext fun k ↦ by
    rcases fin2P_cases k with rfl | rfl
    · simp only [isoPi20Std, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vec2P_zero, h0]
    · simp only [isoPi20Std, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vec2P_zero, vec2P_one, h1])
    (LinearMap.ext fun w ↦ by
      simp only [isoPi20Std, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        vec2P_zero, vec2P_one, dual2P_apply, h2, h3])

/-- Section 4 item 2: `D^6` with periplectic form `omegaD6` is strongly polarized QF-isomorphic
to the `Π T*`-extension of `(lsaBaseD6, connD6)` with `β = 0`. -/
theorem piTStarIso_D6 :
    let _ := lsaD6
    let _ := piTStarLsaD6
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20))
      omegaD6 (LieSuperalgebra.piTStarForm (piBaseGrading piPar20))
      (Submodule.span ℝ {e3, e4}) (Submodule.span ℝ {e1, e2})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoPi20Std :=
  mkPiTStarIso20Std lsaD6 omegaD6 isTorsionFreeFlat_connD6
    (fun _ _ ↦ by simp [lsaD6_bracket_apply])
    (fun _ _ ↦ by simp [lsaD6_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD6_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD6_bracket_apply, vec4_three]; ring)
    (fun _ _ ↦ by
      rw [piTStarForm_dual2P_apply, omegaD6_apply]; simp only [vec2P_zero, vec2P_one]; ring)

/-! ### 3. `D^7_{-1, q}` (Section 4 item 4) -/

/-- Non-abelian `(2|0)` base Lie superalgebra `[u₀, u₁] = u₁` for `D^7_{-1, q}`, `D^7_{p, -1}`,
and `D^8_{-1}`. -/
@[instance_reducible]
def lsaBaseAff20 : LieSuperalgebra ℝ (piBaseGrading piPar20) := lsa20P 1

/-- Torsion-free flat connection on `lsaBaseAff20` for `D^7_{-1, q}`:
`∇ u₀ u₀ = -q u₀`, `∇ u₀ u₁ = u₁` (others zero). -/
def connD7Neg1Left (q : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn20P (-q) 0 1 0 0

theorem isTorsionFreeFlat_connD7Neg1Left (q : ℝ) :
    let _ := lsaBaseAff20
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20) (connD7Neg1Left q) :=
  isTorsionFreeFlat_conn20P (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `D^7_{-1, q}`. -/
@[instance_reducible]
def piTStarLsaD7Neg1Left (q : ℝ) :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20)) :=
  let _ := lsaBaseAff20
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20) (connD7Neg1Left q) 0
    (isTorsionFreeFlat_connD7Neg1Left q).isConnection
    (isTorsionFreeFlat_connD7Neg1Left q).isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `D^7_{-1, q}` with its `Π T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (u₁, 0)`, `e₃ ↦ (0, u₁*)`, `e₄ ↦ (0, u₀*)`. -/
def isoD7Neg1Left : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2P (x 0) (x 1), dual2P (x 3) (x 2))
  map_add' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2P_apply]; ring)
  map_smul' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2P_apply]; ring)
  invFun y := vec4 (y.1 0) (y.1 1) (y.2 (vec2P 0 1)) (y.2 (vec2P 1 0))
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [dual2P_apply]
  right_inv y := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2P y.2]
      simp only [vec4_two, vec4_three, dual2P_apply])

/-- Section 4 item 4: `D^7_{-1, q}` with periplectic form `omegaD7Neg1Left` is strongly polarized
QF-isomorphic to the `Π T*`-extension of `(lsaBaseAff20, connD7Neg1Left q)` with `β = 0`. -/
theorem piTStarIso_D7Neg1Left (q : ℝ) :
    let _ := lsaD7 (-1) q
    let _ := piTStarLsaD7Neg1Left q
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20))
      omegaD7Neg1Left (LieSuperalgebra.piTStarForm (piBaseGrading piPar20))
      (Submodule.span ℝ {e3, e4}) (Submodule.span ℝ {e1, e2})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD7Neg1Left := by
  let _ := lsaD7 (-1) q; let _ := piTStarLsaD7Neg1Left q
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨fun i x ↦ ?_, fun x y ↦ ?_⟩, fun x y ↦ ?_, ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_piTStarGrading_iff]
      change (x 2 = 0 ∧ x 3 = 0) ↔ vec2P (x 0) (x 1) ∈ piBaseGrading piPar20 0 ∧
        dual2P (x 3) (x 2) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar20) 0
      rw [dual2P_mem_piDual20_zero_iff, and_comm]
      exact ⟨fun h ↦ ⟨mem_piBase20_zero _, h⟩, fun h ↦ h.2⟩
    · rw [mem_grading22_one_iff, LieSuperalgebra.mem_piTStarGrading_iff]
      change (x 0 = 0 ∧ x 1 = 0) ↔ vec2P (x 0) (x 1) ∈ piBaseGrading piPar20 1 ∧
        dual2P (x 3) (x 2) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar20) 1
      rw [mem_piBase20_one_iff]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;>
          simp [h0, h1], dual2P_mem_piDual20_one _ _⟩,
        fun ⟨h, _⟩ ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
  · change isoD7Neg1Left ((lsaD7 (-1) q).bracket x y) =
      (piTStarLsaD7Neg1Left q).bracket (vec2P (x 0) (x 1), dual2P (x 3) (x 2))
        (vec2P (y 0) (y 1), dual2P (y 3) (y 2))
    rw [show (piTStarLsaD7Neg1Left q).bracket _ _ = _ from
      piTStar20_bracket_zero_apply (isTorsionFreeFlat_connD7Neg1Left q) _ _ _ _ _ _]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2P_cases k with rfl | rfl
      · simp [isoD7Neg1Left, lsaD7_bracket_apply]
      · simp only [isoD7Neg1Left, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7_bracket_apply, vec4_one, vec2P_zero, vec2P_one]; ring)
      (LinearMap.ext fun w ↦ by
        simp only [isoD7Neg1Left, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsaD7_bracket_apply, vec4_two, vec4_three, vec2P_zero, vec2P_one, dual2P_apply]; ring)
  · change LieSuperalgebra.piTStarForm (piBaseGrading piPar20)
      (vec2P (x 0) (x 1), dual2P (x 3) (x 2)) (vec2P (y 0) (y 1), dual2P (y 3) (y 2)) =
      omegaD7Neg1Left x y
    rw [piTStarForm_dual2P_apply, omegaD7Neg1Left_apply]; simp only [vec2P_zero, vec2P_one]; ring
  · refine map_span_pair_eq_range_inrP isoD7Neg1Left e3 e4
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoD7Neg1Left])
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoD7Neg1Left])
      fun ξ ↦ ⟨ξ (vec2P 0 1), ξ (vec2P 1 0), Prod.ext
        (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoD7Neg1Left])
        (LinearMap.ext fun w ↦ by
          conv_rhs => rw [dual_eq_dual2P ξ]
          simp only [isoD7Neg1Left, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            e3_apply, e4_apply, dual2P_apply]; norm_num; ring)⟩
  · refine map_span_pair_eq_range_inlP isoD7Neg1Left e1 e2
      (LinearMap.ext fun w ↦ by simp [isoD7Neg1Left, dual2P_apply])
      (LinearMap.ext fun w ↦ by simp [isoD7Neg1Left, dual2P_apply])
      fun u ↦ ⟨u 0, u 1, Prod.ext
        (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [isoD7Neg1Left])
        (LinearMap.ext fun w ↦ by simp [isoD7Neg1Left, dual2P_apply])⟩

/-! ### 4. `D^7_{p, -1}` (Section 4 item 6a at `p = 1` and general `p : ℝ`) -/

/-- Torsion-free flat connection on `lsaBaseAff20` for `D^7_{p, -1}`:
`∇ u₀ u₀ = -p u₀`, `∇ u₀ u₁ = u₁` (others zero). -/
def connD7Neg1Right (p : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn20P (-p) 0 1 0 0

theorem isTorsionFreeFlat_connD7Neg1Right (p : ℝ) :
    let _ := lsaBaseAff20
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20) (connD7Neg1Right p) :=
  isTorsionFreeFlat_conn20P (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `D^7_{p, -1}`. -/
@[instance_reducible]
def piTStarLsaD7Neg1Right (p : ℝ) :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20)) :=
  let _ := lsaBaseAff20
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20) (connD7Neg1Right p) 0
    (isTorsionFreeFlat_connD7Neg1Right p).isConnection
    (isTorsionFreeFlat_connD7Neg1Right p).isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Section 4 item 6a (and general `p : ℝ`): `D^7_{p, -1}` with periplectic form
`omegaD7Neg1Right` is strongly polarized QF-isomorphic to the `Π T*`-extension of
`(lsaBaseAff20, connD7Neg1Right p)` with `β = 0`. -/
theorem piTStarIso_D7Neg1Right (p : ℝ) :
    let _ := lsaD7 p (-1)
    let _ := piTStarLsaD7Neg1Right p
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20))
      omegaD7Neg1Right (LieSuperalgebra.piTStarForm (piBaseGrading piPar20))
      (Submodule.span ℝ {e3, e4}) (Submodule.span ℝ {e1, e2})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoPi20Std :=
  mkPiTStarIso20Std (lsaD7 p (-1)) omegaD7Neg1Right (isTorsionFreeFlat_connD7Neg1Right p)
    (fun _ _ ↦ by simp [lsaD7_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD7_bracket_apply, vec4_one]; ring)
    (fun _ _ ↦ by simp only [lsaD7_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD7_bracket_apply, vec4_three]; ring)
    (fun _ _ ↦ by
      rw [piTStarForm_dual2P_apply, omegaD7Neg1Right_apply]; simp only [vec2P_zero, vec2P_one]
      ring)

/-- Corollary (Section 4 item 6a): `D^7_{1, -1}` with odd form `omegaD7Neg1Right` is a
`Π T*`-extension. -/
theorem piTStarIso_D7_1_neg1_odd :
    let _ := lsaD7 1 (-1)
    let _ := piTStarLsaD7Neg1Right 1
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20))
      omegaD7Neg1Right (LieSuperalgebra.piTStarForm (piBaseGrading piPar20))
      (Submodule.span ℝ {e3, e4}) (Submodule.span ℝ {e1, e2})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoPi20Std :=
  piTStarIso_D7Neg1Right 1

/-! ### 5. `D^8_{-1}` (Section 4 item 8) -/

/-- Torsion-free flat connection on `lsaBaseAff20` for `D^8_{-1}`:
`∇ u₀ u₀ = u₀ - u₁`, `∇ u₀ u₁ = u₁` (others zero). -/
def connD8Neg1 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := conn20P 1 (-1) 1 0 0

theorem isTorsionFreeFlat_connD8Neg1 :
    let _ := lsaBaseAff20
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar20) connD8Neg1 :=
  isTorsionFreeFlat_conn20P (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `D^8_{-1}`. -/
@[instance_reducible]
def piTStarLsaD8Neg1 :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20)) :=
  let _ := lsaBaseAff20
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar20) connD8Neg1 0
    isTorsionFreeFlat_connD8Neg1.isConnection isTorsionFreeFlat_connD8Neg1.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Section 4 item 8: `D^8_{-1}` with periplectic form `omegaD8Neg1` is strongly polarized
QF-isomorphic to the `Π T*`-extension of `(lsaBaseAff20, connD8Neg1)` with `β = 0`. -/
theorem piTStarIso_D8Neg1 :
    let _ := lsaD8 (-1)
    let _ := piTStarLsaD8Neg1
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar20))
      omegaD8Neg1 (LieSuperalgebra.piTStarForm (piBaseGrading piPar20))
      (Submodule.span ℝ {e3, e4}) (Submodule.span ℝ {e1, e2})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoPi20Std :=
  mkPiTStarIso20Std (lsaD8 (-1)) omegaD8Neg1 isTorsionFreeFlat_connD8Neg1
    (fun _ _ ↦ by simp [lsaD8_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD8_bracket_apply, vec4_one]; ring)
    (fun _ _ ↦ by simp only [lsaD8_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD8_bracket_apply, vec4_three]; ring)
    (fun _ _ ↦ by
      rw [piTStarForm_dual2P_apply, omegaD8Neg1_apply]; simp only [vec2P_zero, vec2P_one]; ring)

/-! ### 6. `D^{10}_q` for `q ≠ -1` (Section 4 item 10) -/

/-- Base `(1|1)` Lie superalgebra `[u₀, u₁] = q u₁` for `D^{10}_q`. -/
@[instance_reducible]
def lsaBaseD10 (q : ℝ) : LieSuperalgebra ℝ (piBaseGrading piPar11) := lsa11P q 0 (by ring)

/-- Torsion-free flat connection on `lsaBaseD10 q`:
`∇ u₀ u₀ = -(q + 1) u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -(q + 1) u₁`, `∇ u₁ u₁ = 0`. -/
def connD10 (q : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11P (-(q + 1)) (-1) (-(q + 1)) 0

theorem isTorsionFreeFlat_connD10 (q : ℝ) :
    let _ := lsaBaseD10 q
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11) (connD10 q) :=
  isTorsionFreeFlat_conn11P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `D^{10}_q`. -/
@[instance_reducible]
def piTStarLsaD10 (q : ℝ) :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11)) :=
  let _ := lsaBaseD10 q
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) (connD10 q) 0
    (isTorsionFreeFlat_connD10 q).isConnection
    (isTorsionFreeFlat_connD10 q).isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Linear equivalence identifying `D^{10}_q` (`q ≠ -1`) with its `Π T*`-extension:
`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, u₁*)`, `e₃ ↦ (0, -(q + 1) u₀*)`, `e₄ ↦ (u₁, 0)`. -/
def isoD10 {q : ℝ} (hq : q ≠ -1) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) :=
  mkDiagIsoP11 (-(q + 1)) 1 (neg_ne_zero.mpr fun h ↦ hq (by linarith)) one_ne_zero

/-- Section 4 item 10: `D^{10}_q` (`q ≠ -1`) with periplectic form `omegaD10 q` is strongly
polarized QF-isomorphic to the `Π T*`-extension of `(lsaBaseD10 q, connD10 q)` with `β = 0`. -/
theorem piTStarIso_D10 {q : ℝ} (hq : q ≠ -1) :
    let _ := lsaD10 q
    let _ := piTStarLsaD10 q
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11))
      (omegaD10 q) (LieSuperalgebra.piTStarForm (piBaseGrading piPar11))
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (isoD10 hq) :=
  mkPiTStarIso11 (lsaD10 q) (omegaD10 q) (by ring) (isTorsionFreeFlat_connD10 q) (-(q + 1)) 1
    (neg_ne_zero.mpr fun h ↦ hq (by linarith)) one_ne_zero
    (fun _ _ ↦ by simp [lsaD10_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD10_bracket_apply, vec4_three])
    (fun _ _ ↦ by simp only [lsaD10_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD10_bracket_apply, vec4_one]; ring)
    (fun _ _ ↦ by
      rw [piTStarForm_dual2P_apply, omegaD10_apply]; simp only [vec2P_zero, vec2P_one]; ring)

/-! ### 7. `(D^{10}_0)^1` odd (Section 4 item 17a) -/

/-- Base `(1|1)` Lie superalgebra `[u₁, u₁] = u₀` for `(D^{10}_0)^1` odd. -/
@[instance_reducible]
def lsaBaseD10Zero1Odd : LieSuperalgebra ℝ (piBaseGrading piPar11) := lsa11P 0 1 (by ring)

/-- Torsion-free flat connection on `lsaBaseD10Zero1Odd`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = (1/2) u₀`. -/
def connD10Zero1Odd : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11P (-1) (-1) (-1) (1 / 2)

theorem isTorsionFreeFlat_connD10Zero1Odd :
    let _ := lsaBaseD10Zero1Odd
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11) connD10Zero1Odd :=
  isTorsionFreeFlat_conn11P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `(D^{10}_0)^1` odd. -/
@[instance_reducible]
def piTStarLsaD10Zero1Odd :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11)) :=
  let _ := lsaBaseD10Zero1Odd
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) connD10Zero1Odd 0
    isTorsionFreeFlat_connD10Zero1Odd.isConnection isTorsionFreeFlat_connD10Zero1Odd.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Section 4 item 17a: `(D^{10}_0)^1` with periplectic form `-omegaD10Zero1Odd` is strongly
polarized QF-isomorphic to the `Π T*`-extension of `(lsaBaseD10Zero1Odd, connD10Zero1Odd)` via
`isoD5` (`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, -u₁*)`, `e₃ ↦ (0, u₀*)`, `e₄ ↦ (u₁, 0)`). -/
theorem piTStarIso_D10Zero1Odd :
    let _ := lsaD10Zero1
    let _ := piTStarLsaD10Zero1Odd
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11))
      (-omegaD10Zero1Odd) (LieSuperalgebra.piTStarForm (piBaseGrading piPar11))
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD5 :=
  mkPiTStarIso11 lsaD10Zero1 (-omegaD10Zero1Odd) (by ring) isTorsionFreeFlat_connD10Zero1Odd 1 (-1)
    one_ne_zero (by norm_num)
    (fun _ _ ↦ by simp only [lsaD10Zero1_bracket_apply, vec4_zero]; ring)
    (fun _ _ ↦ by simp [lsaD10Zero1_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD10Zero1_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD10Zero1_bracket_apply, vec4_one]; ring)
    (fun x y ↦ by
      change _ = -(omegaD10Zero1Odd x y)
      rw [piTStarForm_dual2P_apply, omegaD10Zero1Odd_apply]
      simp only [vec2P_zero, vec2P_one]; ring)

/-! ### 8. `(D^{10}_0)^2` odd (Section 4 item 18a) -/

/-- Base `(1|1)` Lie superalgebra `[u₁, u₁] = -u₀` for `(D^{10}_0)^2` odd. -/
@[instance_reducible]
def lsaBaseD10Zero2Odd : LieSuperalgebra ℝ (piBaseGrading piPar11) := lsa11P 0 (-1) (by ring)

/-- Torsion-free flat connection on `lsaBaseD10Zero2Odd`:
`∇ u₀ u₀ = -u₀`, `∇ u₀ u₁ = -u₁`, `∇ u₁ u₀ = -u₁`, `∇ u₁ u₁ = -(1/2) u₀`. -/
def connD10Zero2Odd : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  conn11P (-1) (-1) (-1) (-(1 / 2))

theorem isTorsionFreeFlat_connD10Zero2Odd :
    let _ := lsaBaseD10Zero2Odd
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar11) connD10Zero2Odd :=
  isTorsionFreeFlat_conn11P (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

/-- `Π T*`-extension Lie superalgebra for `(D^{10}_0)^2` odd. -/
@[instance_reducible]
def piTStarLsaD10Zero2Odd :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11)) :=
  let _ := lsaBaseD10Zero2Odd
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar11) connD10Zero2Odd 0
    isTorsionFreeFlat_connD10Zero2Odd.isConnection isTorsionFreeFlat_connD10Zero2Odd.isFlat
    (LieSuperalgebra.isSuperTwoCocycle_zero _ _ _)

/-- Section 4 item 18a: `(D^{10}_0)^2` with periplectic form `-omegaD10Zero2Odd` is strongly
polarized QF-isomorphic to the `Π T*`-extension of `(lsaBaseD10Zero2Odd, connD10Zero2Odd)` via
`isoD5` (`e₁ ↦ (u₀, 0)`, `e₂ ↦ (0, -u₁*)`, `e₃ ↦ (0, u₀*)`, `e₄ ↦ (u₁, 0)`). -/
theorem piTStarIso_D10Zero2Odd :
    let _ := lsaD10Zero2
    let _ := piTStarLsaD10Zero2Odd
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar11))
      (-omegaD10Zero2Odd) (LieSuperalgebra.piTStarForm (piBaseGrading piPar11))
      (Submodule.span ℝ {e2, e3}) (Submodule.span ℝ {e1, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      isoD5 :=
  mkPiTStarIso11 lsaD10Zero2 (-omegaD10Zero2Odd) (by ring) isTorsionFreeFlat_connD10Zero2Odd 1 (-1)
    one_ne_zero (by norm_num)
    (fun _ _ ↦ by simp only [lsaD10Zero2_bracket_apply, vec4_zero]; ring)
    (fun _ _ ↦ by simp [lsaD10Zero2_bracket_apply])
    (fun _ _ ↦ by simp only [lsaD10Zero2_bracket_apply, vec4_two]; ring)
    (fun _ _ ↦ by simp only [lsaD10Zero2_bracket_apply, vec4_one]; ring)
    (fun x y ↦ by
      change _ = -(omegaD10Zero2Odd x y)
      rw [piTStarForm_dual2P_apply, omegaD10Zero2Odd_apply]
      simp only [vec2P_zero, vec2P_one]; ring)

/-! ### 9. `(2A_{1,1} + 2A)^3_{1/2}` (Section 4 item 21, nontrivial cyclic `2`-cocycle) -/

/-- Abelian `(0|2)` base Lie superalgebra for `(2A_{1,1} + 2A)^3_{1/2}`. -/
@[instance_reducible]
def lsaBase2A11Plus2A3Half : LieSuperalgebra ℝ (piBaseGrading piPar02) :=
  LieSuperalgebra.abelianLieSuperalgebra (piBaseGrading piPar02)

theorem isTorsionFreeFlat_zero_02 :
    let _ := lsaBase2A11Plus2A3Half
    LieSuperalgebra.IsTorsionFreeFlat (piBaseGrading piPar02)
      (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
  let _ := lsaBase2A11Plus2A3Half
  LieSuperalgebra.isTorsionFreeFlat_zero_of_bracket_eq_zero _
    (LieSuperalgebra.abelianLieSuperalgebra_bracket _)

/-- Nontrivial cyclic `2`-cocycle `β` for `(2A_{1,1} + 2A)^3_{1/2}`:
`β u₀ u₀ = -u₁*`, `β u₁ u₁ = u₀*`, `β u₀ u₁ = β u₁ u₀ = (1/2) (u₀* - u₁*)`. -/
def cocycle2A11Plus2A3Half :
    (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ dual2P (u 1 * v 1 + (1 / 2) * (u 0 * v 1 + u 1 * v 0))
      (-(u 0 * v 0) - (1 / 2) * (u 0 * v 1 + u 1 * v 0)))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.add_apply, Pi.add_apply, dual2P_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, dual2P_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.add_apply, Pi.add_apply, dual2P_apply]; ring)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, dual2P_apply]; ring)

@[simp] theorem cocycle2A11Plus2A3Half_apply (u v : Fin 2 → ℝ) :
    cocycle2A11Plus2A3Half u v =
      dual2P (u 1 * v 1 + (1 / 2) * (u 0 * v 1 + u 1 * v 0))
        (-(u 0 * v 0) - (1 / 2) * (u 0 * v 1 + u 1 * v 0)) := by rfl

/-- `cocycle2A11Plus2A3Half` is a Chevalley–Eilenberg super `2`-cocycle for the trivial
representation `piDualConnRep (piBaseGrading piPar02) 0`. -/
theorem isSuperTwoCocycle_cocycle2A11Plus2A3Half :
    let _ := lsaBase2A11Plus2A3Half
    LieSuperalgebra.IsSuperTwoCocycle (piBaseGrading piPar02)
      (LieSuperalgebra.piDualGrading (piBaseGrading piPar02))
      (LieSuperalgebra.piDualConnRep (piBaseGrading piPar02) 0) cocycle2A11Plus2A3Half := by
  let _ := lsaBase2A11Plus2A3Half
  rw [LieSuperalgebra.isSuperTwoCocycle_iff]
  refine ⟨fun i j u v hu hv ↦ ?_, fun i j u v hu hv ↦ ?_, fun i j k u v w _ _ _ ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_piBase02_zero_iff.mp hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
    · rw [mem_piBase02_zero_iff.mp hu, map_zero, LinearMap.zero_apply]; exact zero_mem _
    · rw [mem_piBase02_zero_iff.mp hv, map_zero]; exact zero_mem _
    · rw [zmod2P_one_add_one, cocycle2A11Plus2A3Half_apply]; exact dual2P_mem_piDual02_zero _ _
  · refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.neg_apply, LinearMap.smul_apply, koszulSign_zsmul_realP]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_piBase02_zero_iff.mp hu]; simp
    · rw [mem_piBase02_zero_iff.mp hu]; simp
    · rw [mem_piBase02_zero_iff.mp hv]; simp
    · simp only [cocycle2A11Plus2A3Half_apply, dual2P_apply, ks11P]; ring
  · refine LinearMap.ext fun z ↦ ?_
    have hrep0 : ∀ a ξ, LieSuperalgebra.piDualConnRep (piBaseGrading piPar02) 0 a ξ z = 0 :=
      fun _ _ ↦ by rw [LieSuperalgebra.piDualConnRep_apply]; simp
    have hbr0 : ∀ a b, LieSuperalgebra.bracket (piBaseGrading piPar02) a b = 0 := fun _ _ ↦ by
      simp [LieSuperalgebra.abelianLieSuperalgebra_bracket]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      hrep0, hbr0, map_zero, sub_self, smul_zero, add_zero]

/-- `cocycle2A11Plus2A3Half` is cyclic, ensuring `piTStarForm` is closed on
`(2A_{1,1} + 2A)^3_{1/2}`. -/
theorem isCyclicTwoCocycle_cocycle2A11Plus2A3Half :
    LieSuperalgebra.IsCyclicTwoCocycle (piBaseGrading piPar02) cocycle2A11Plus2A3Half := by
  rw [LieSuperalgebra.isCyclicTwoCocycle_iff]; intro i j k u v w hu hv hw
  by_cases hi : i = 0; · subst hi; rw [mem_piBase02_zero_iff.mp hu]; simp
  by_cases hj : j = 0; · subst hj; rw [mem_piBase02_zero_iff.mp hv]; simp
  by_cases hk : k = 0; · subst hk; rw [mem_piBase02_zero_iff.mp hw]; simp
  obtain rfl := (eq_zero_or_eq_one i).resolve_left hi
  obtain rfl := (eq_zero_or_eq_one j).resolve_left hj
  obtain rfl := (eq_zero_or_eq_one k).resolve_left hk
  simp only [koszulSign_zsmul_realP, cocycle2A11Plus2A3Half_apply, dual2P_apply, ks11P]; ring

/-- `Π T*`-extension Lie superalgebra for `(2A_{1,1} + 2A)^3_{1/2}`. -/
@[instance_reducible]
def piTStarLsa2A11Plus2A3Half :
    LieSuperalgebra ℝ (LieSuperalgebra.piTStarGrading (piBaseGrading piPar02)) :=
  let _ := lsaBase2A11Plus2A3Half
  LieSuperalgebra.piTStarLieSuperalgebra (piBaseGrading piPar02) 0 cocycle2A11Plus2A3Half
    isTorsionFreeFlat_zero_02.isConnection isTorsionFreeFlat_zero_02.isFlat
    isSuperTwoCocycle_cocycle2A11Plus2A3Half

/-- Linear equivalence identifying `(2A_{1,1} + 2A)^3_{1/2}` with its `Π T*`-extension:
`e₁ ↦ (0, -u₁*)`, `e₂ ↦ (0, u₀*)`, `e₃ ↦ (u₀, 0)`, `e₄ ↦ (u₁, 0)`. -/
def iso2A11Plus2A3Half : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) × Module.Dual ℝ (Fin 2 → ℝ) where
  toFun x := (vec2P (x 2) (x 3), dual2P (x 1) (-x 0))
  map_add' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.snd_add, LinearMap.add_apply, Pi.add_apply, dual2P_apply]; ring)
  map_smul' _ _ := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun _ ↦ by
      simp only [Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, dual2P_apply]; ring)
  invFun y := vec4 (-y.2 (vec2P 0 1)) (y.2 (vec2P 1 0)) (y.1 0) (y.1 1)
  left_inv x := funext fun k ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [dual2P_apply]
  right_inv y := Prod.ext (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp)
    (LinearMap.ext fun w ↦ by
      conv_rhs => rw [dual_eq_dual2P y.2]
      simp only [vec4_zero, vec4_one, dual2P_apply]; ring)

/-- Section 4 item 21: `(2A_{1,1} + 2A)^3_{1/2}` with periplectic form `omega2A11Plus2A3Half` is
strongly polarized QF-isomorphic to the `Π T*`-extension of `(lsaBase2A11Plus2A3Half, 0)` by the
nontrivial cyclic `2`-cocycle `cocycle2A11Plus2A3Half`. -/
theorem piTStarIso_2A11Plus2A3_half :
    let _ := lsa2A11Plus2A3 (1 / 2)
    let _ := piTStarLsa2A11Plus2A3Half
    LieSuperalgebra.IsStronglyPolarizedQFIso grading22
      (LieSuperalgebra.piTStarGrading (piBaseGrading piPar02))
      omega2A11Plus2A3Half (LieSuperalgebra.piTStarForm (piBaseGrading piPar02))
      (Submodule.span ℝ {e1, e2}) (Submodule.span ℝ {e3, e4})
      (LinearMap.range (LinearMap.inr ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      (LinearMap.range (LinearMap.inl ℝ (Fin 2 → ℝ) (Module.Dual ℝ (Fin 2 → ℝ))))
      iso2A11Plus2A3Half := by
  let _ := lsa2A11Plus2A3 (1 / 2); let _ := piTStarLsa2A11Plus2A3Half
  rw [LieSuperalgebra.isStronglyPolarizedQFIso_iff, LieSuperalgebra.isGradedLieSuperIso_iff]
  refine ⟨⟨fun i x ↦ ?_, fun x y ↦ ?_⟩, fun x y ↦ ?_, ?_, ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_grading22_zero_iff, LieSuperalgebra.mem_piTStarGrading_iff]
      change (x 2 = 0 ∧ x 3 = 0) ↔ vec2P (x 2) (x 3) ∈ piBaseGrading piPar02 0 ∧
        dual2P (x 1) (-x 0) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar02) 0
      rw [mem_piBase02_zero_iff]
      exact ⟨fun ⟨h2, h3⟩ ↦ ⟨funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;>
          simp [h2, h3], dual2P_mem_piDual02_zero _ _⟩,
        fun ⟨h, _⟩ ↦ ⟨congrFun h 0, congrFun h 1⟩⟩
    · rw [mem_grading22_one_iff, LieSuperalgebra.mem_piTStarGrading_iff]
      change (x 0 = 0 ∧ x 1 = 0) ↔ vec2P (x 2) (x 3) ∈ piBaseGrading piPar02 1 ∧
        dual2P (x 1) (-x 0) ∈ LieSuperalgebra.piDualGrading (piBaseGrading piPar02) 1
      rw [dual2P_mem_piDual02_one_iff, neg_eq_zero, and_comm]
      exact ⟨fun h ↦ ⟨mem_piBase02_one _, h⟩, fun h ↦ h.2⟩
  · let _ := lsaBase2A11Plus2A3Half
    have hdec : ∀ z : Fin 4 → ℝ, iso2A11Plus2A3Half z =
        (0, dual2P (z 1) (-z 0)) + (vec2P (z 2) (z 3), 0) :=
      fun _ ↦ Prod.ext (by simp [iso2A11Plus2A3Half]) (by simp [iso2A11Plus2A3Half])
    change iso2A11Plus2A3Half ((lsa2A11Plus2A3 (1 / 2)).bracket x y) =
      piTStarLsa2A11Plus2A3Half.bracket (iso2A11Plus2A3Half x) (iso2A11Plus2A3Half y)
    rw [show piTStarLsa2A11Plus2A3Half.bracket _ _ = _ from
      piTStar_bracket_decomp piPar02 0 cocycle2A11Plus2A3Half
        isTorsionFreeFlat_zero_02.isConnection isTorsionFreeFlat_zero_02.isFlat
        isSuperTwoCocycle_cocycle2A11Plus2A3Half (hdec x) (hdec y)
        (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨zero_mem _, dual2P_mem_piDual02_zero _ _⟩)
        (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨mem_piBase02_one _, zero_mem _⟩)
        (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨zero_mem _, dual2P_mem_piDual02_zero _ _⟩)
        (LieSuperalgebra.mem_piTStarGrading_iff.mpr ⟨mem_piBase02_one _, zero_mem _⟩)]
    have hrep0 : ∀ a ξ w, LieSuperalgebra.piDualConnRep (piBaseGrading piPar02) 0 a ξ w = 0 :=
      fun _ _ _ ↦ by rw [LieSuperalgebra.piDualConnRep_apply]; simp
    have hbr0 : ∀ a b, LieSuperalgebra.bracket (piBaseGrading piPar02) a b = 0 := fun _ _ ↦ by
      simp [LieSuperalgebra.abelianLieSuperalgebra_bracket]
    refine Prod.ext (funext fun k ↦ by
      rcases fin2P_cases k with rfl | rfl <;>
        (simp only [iso2A11Plus2A3Half, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsa2A11Plus2A3_bracket_apply, vec4_two, vec4_three, vec2P_zero, vec2P_one,
          Prod.fst_add, Pi.add_apply, hbr0, Pi.zero_apply]; ring))
      (LinearMap.ext fun w ↦ by
        simp only [iso2A11Plus2A3Half, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          lsa2A11Plus2A3_bracket_apply, vec4_zero, vec4_one, Prod.snd_add, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.smul_apply, hrep0, cocycle2A11Plus2A3Half_apply,
          dual2P_apply, vec2P_zero, vec2P_one, Pi.zero_apply, smul_zero]; ring)
  · change LieSuperalgebra.piTStarForm (piBaseGrading piPar02)
      (vec2P (x 2) (x 3), dual2P (x 1) (-x 0)) (vec2P (y 2) (y 3), dual2P (y 1) (-y 0)) =
      omega2A11Plus2A3Half x y
    rw [piTStarForm_dual2P_apply, omega2A11Plus2A3Half_apply]; simp only [vec2P_zero, vec2P_one]
    ring
  · refine map_span_pair_eq_range_inrP iso2A11Plus2A3Half e1 e2
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [iso2A11Plus2A3Half])
      (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [iso2A11Plus2A3Half])
      fun ξ ↦ ⟨-ξ (vec2P 0 1), ξ (vec2P 1 0), Prod.ext
        (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [iso2A11Plus2A3Half])
        (LinearMap.ext fun w ↦ by
          conv_rhs => rw [dual_eq_dual2P ξ]
          simp only [iso2A11Plus2A3Half, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
            e1_apply, e2_apply, dual2P_apply]; norm_num; ring)⟩
  · refine map_span_pair_eq_range_inlP iso2A11Plus2A3Half e3 e4
      (LinearMap.ext fun w ↦ by simp [iso2A11Plus2A3Half, dual2P_apply])
      (LinearMap.ext fun w ↦ by simp [iso2A11Plus2A3Half, dual2P_apply])
      fun u ↦ ⟨u 0, u 1, Prod.ext
        (funext fun k ↦ by rcases fin2P_cases k with rfl | rfl <;> simp [iso2A11Plus2A3Half])
        (LinearMap.ext fun w ↦ by simp [iso2A11Plus2A3Half, dual2P_apply])⟩

end Papers.arxiv_2410_01520
