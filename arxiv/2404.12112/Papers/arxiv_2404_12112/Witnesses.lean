module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.RingTheory.RotaBaxter.Basic
public import Papers.arxiv_2404_12112.Morphisms

/-!
# Concrete Non-Degenerate Witnesses for BiHom-Supertrialgebras

Non-degenerate dual-number associative and Yau-twisted BiHom-supertrialgebra witnesses,
Rota–Baxter BiHom-superalgebra witnesses on `R × R`, averaging-operator witnesses, and
annihilator/surjectivity lemmas for joint satisfiability checks across Sections 2 and 3.

## Main declarations

- `Papers.arxiv_2404_12112.dualNumMul`, `Papers.arxiv_2404_12112.stdDualNumTrialgebra`,
  `Papers.arxiv_2404_12112.dualNumScale`, `Papers.arxiv_2404_12112.twistDualNumTrialgebra`:
  Yau-twisted dual-number BiHom-associative supertrialgebra parameterized by `u, v : R`.
- `Papers.arxiv_2404_12112.dualNumEvenProj`,
  `Papers.arxiv_2404_12112.isAveragingOp_dualNumEvenProj`:
  nontrivial averaging operator on `twistDualNumTrialgebra R u v`.
- `Papers.arxiv_2404_12112.prodBiHomSuperAlgebra`,
  `Papers.arxiv_2404_12112.isRotaBaxterOp_fstProjProd`:
  non-degenerate Rota–Baxter BiHom-associative superalgebra witness of weight `-1` on `R × R`.
- Rational non-degeneracy, surjectivity, averaging-operator, and annihilator-triviality witnesses
  on `twistDualNumTrialgebra ℚ 2 3`.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`):
  non-vacuity and intended-domain witnesses for Definitions 2.1, 2.2, 2.7, 2.13,
  Propositions 2.4–2.12 in Section 2, and derivation/center propositions in Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra

/-! ### Dual-number supertrialgebra witness and non-degeneracy checks -/

section DualNumWitness
variable (R : Type*) [CommRing R]

/-- Multiplication of dual numbers `(a₀, a₁) * (b₀, b₁) = (a₀ b₀, a₀ b₁ + a₁ b₀)` on `R × R`. -/
def dualNumMul : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R (fun a b ↦ (a.1 * b.1, a.1 * b.2 + a.2 * b.1))
    (fun _ _ _ ↦ Prod.ext (add_mul _ _ _) (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun _ _ _ ↦ Prod.ext (smul_mul_assoc _ _ _)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))
    (fun _ _ _ ↦ Prod.ext (mul_add _ _ _) (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun _ _ _ ↦ Prod.ext (mul_smul_comm _ _ _)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))

@[simp, grind =] theorem dualNumMul_apply (a b : R × R) :
    dualNumMul R a b = (a.1 * b.1, a.1 * b.2 + a.2 * b.1) := by rfl

/-- Associativity of `dualNumMul R`. -/
theorem dualNumMul_assoc (a b c : R × R) :
    dualNumMul R (dualNumMul R a b) c = dualNumMul R a (dualNumMul R b c) :=
  Prod.ext (mul_assoc _ _ _) (by simp only [dualNumMul_apply]; ring)

/-- `dualNumMul R` is an even bilinear map on `(R × R, prodGrading R R R)`. -/
theorem isHomogeneousBilinearMap_zero_dualNumMul :
    IsHomogeneousBilinearMap (prodGrading R R R) 0 (dualNumMul R) := by
  intro i j a b ha hb
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [mem_prodGrading_zero_iff] at ha hb; simp [ha, hb]
  · rw [mem_prodGrading_zero_iff] at ha; rw [mem_prodGrading_one_iff] at hb; simp [ha, hb]
  · rw [mem_prodGrading_one_iff] at ha; rw [mem_prodGrading_zero_iff] at hb; simp [ha, hb]
  · rw [mem_prodGrading_one_iff] at ha hb
    rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, mem_prodGrading_zero_iff]; simp [ha, hb]

/-- Standard associative supertrialgebra built on `(R × R) × (R × R)` from `dualNumMul R`. -/
def stdDualNumTrialgebra :
    AssocSuperTrialgebra R (directProdGrading R (prodGrading R R R) (prodGrading R R R)) where
  dashv := LinearMap.mk₂ R (fun x y ↦ (dualNumMul R x.1 y.1, dualNumMul R x.2 y.1))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.fst_add, map_add, LinearMap.add_apply]; rfl)
      (by rw [Prod.snd_add, map_add, LinearMap.add_apply]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.smul_fst, map_smul, LinearMap.smul_apply]; rfl)
      (by rw [Prod.smul_snd, map_smul, LinearMap.smul_apply]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.fst_add, map_add]; rfl)
      (by rw [Prod.fst_add, Prod.snd_add]; dsimp only; rw [map_add]))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.smul_fst, map_smul]; rfl)
      (by rw [Prod.smul_fst, Prod.smul_snd]; dsimp only; rw [map_smul]))
  vdash := LinearMap.mk₂ R (fun x y ↦ (dualNumMul R x.1 y.1, dualNumMul R x.1 y.2))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.fst_add, map_add, LinearMap.add_apply]; rfl)
      (by rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.smul_fst, map_smul, LinearMap.smul_apply]; rfl)
      (by rw [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.fst_add, map_add]; rfl)
      (by rw [Prod.snd_add, map_add]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.smul_fst, map_smul]; rfl)
      (by rw [Prod.smul_snd, map_smul]; rfl))
  botOp := LinearMap.mk₂ R (fun x y ↦ (dualNumMul R x.1 y.1, dualNumMul R x.2 y.2))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.fst_add, map_add, LinearMap.add_apply]; rfl)
      (by rw [Prod.snd_add, map_add, LinearMap.add_apply]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.smul_fst, map_smul, LinearMap.smul_apply]; rfl)
      (by rw [Prod.smul_snd, map_smul, LinearMap.smul_apply]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.fst_add, map_add]; rfl)
      (by rw [Prod.snd_add, map_add]; rfl))
    (fun _ _ _ ↦ Prod.ext (by rw [Prod.smul_fst, map_smul]; rfl)
      (by rw [Prod.smul_snd, map_smul]; rfl))
  even_dashv _ _ _ _ hx hy := (mem_directProdGrading_iff R).mpr
    ⟨isHomogeneousBilinearMap_zero_dualNumMul R ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).1,
     isHomogeneousBilinearMap_zero_dualNumMul R ((mem_directProdGrading_iff R).mp hx).2
        ((mem_directProdGrading_iff R).mp hy).1⟩
  even_vdash _ _ _ _ hx hy := (mem_directProdGrading_iff R).mpr
    ⟨isHomogeneousBilinearMap_zero_dualNumMul R ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).1,
     isHomogeneousBilinearMap_zero_dualNumMul R ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).2⟩
  even_botOp _ _ _ _ hx hy := (mem_directProdGrading_iff R).mpr
    ⟨isHomogeneousBilinearMap_zero_dualNumMul R ((mem_directProdGrading_iff R).mp hx).1
        ((mem_directProdGrading_iff R).mp hy).1,
     isHomogeneousBilinearMap_zero_dualNumMul R ((mem_directProdGrading_iff R).mp hx).2
        ((mem_directProdGrading_iff R).mp hy).2⟩
  dashv_dashv_eq_dashv_dashv _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  dashv_dashv_eq_dashv_vdash _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  dashv_dashv_eq_dashv_botOp _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  vdash_dashv_eq_vdash_dashv _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  botOp_dashv_eq_botOp_dashv _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  dashv_vdash_eq_vdash_vdash _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  vdash_vdash_eq_vdash_vdash _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  botOp_vdash_eq_vdash_vdash _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  dashv_botOp_eq_botOp_vdash _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  vdash_botOp_eq_vdash_botOp _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)
  botOp_botOp_eq_botOp_botOp _ _ _ := Prod.ext (dualNumMul_assoc R _ _ _) (dualNumMul_assoc R _ _ _)

@[simp, grind =] theorem stdDualNumTrialgebra_dashv_apply (x y : (R × R) × (R × R)) :
    (stdDualNumTrialgebra R).dashv x y = (dualNumMul R x.1 y.1, dualNumMul R x.2 y.1) := by rfl
@[simp, grind =] theorem stdDualNumTrialgebra_vdash_apply (x y : (R × R) × (R × R)) :
    (stdDualNumTrialgebra R).vdash x y = (dualNumMul R x.1 y.1, dualNumMul R x.1 y.2) := by rfl
@[simp, grind =] theorem stdDualNumTrialgebra_botOp_apply (x y : (R × R) × (R × R)) :
    (stdDualNumTrialgebra R).botOp x y = (dualNumMul R x.1 y.1, dualNumMul R x.2 y.2) := by rfl

/-- Scaling the odd dual-number coordinates by `u : R` on `(R × R) × (R × R)`. -/
def dualNumScale (u : R) : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) where
  toFun x := ((x.1.1, u • x.1.2), (x.2.1, u • x.2.2))
  map_add' _ _ := Prod.ext (Prod.ext rfl (smul_add _ _ _)) (Prod.ext rfl (smul_add _ _ _))
  map_smul' r x := Prod.ext (Prod.ext rfl (smul_comm u r x.1.2))
    (Prod.ext rfl (smul_comm u r x.2.2))

@[simp, grind =] theorem dualNumScale_apply (u : R) (x : (R × R) × (R × R)) :
    dualNumScale R u x = ((x.1.1, u • x.1.2), (x.2.1, u • x.2.2)) := by rfl

/-- `dualNumScale R u` is homogeneous of degree `0`. -/
theorem isHomogeneous_zero_dualNumScale (u : R) :
    TauCeti.LinearMap.IsHomogeneous (dualNumScale R u)
      (directProdGrading R (prodGrading R R R) (prodGrading R R R))
      (directProdGrading R (prodGrading R R R) (prodGrading R R R)) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rw [mem_directProdGrading_iff] at hx
    rw [add_zero, mem_directProdGrading_iff]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> simp_all

/-- Scaling endomorphisms commute with each other. -/
theorem dualNumScale_comp_comm (u v : R) :
    (dualNumScale R u).comp (dualNumScale R v) = (dualNumScale R v).comp (dualNumScale R u) :=
  LinearMap.ext fun x ↦ by simp [mul_left_comm]

private lemma dualNumScale_pair_mul (u : R) (a b : R × R) :
    ((dualNumMul R a b).1, u • (dualNumMul R a b).2) =
      dualNumMul R (a.1, u • a.2) (b.1, u • b.2) :=
  Prod.ext rfl (by simp only [dualNumMul_apply, smul_eq_mul]; ring)

theorem dualNumScale_map_dashv (u : R) (x y : (R × R) × (R × R)) :
    dualNumScale R u ((stdDualNumTrialgebra R).dashv x y) =
      (stdDualNumTrialgebra R).dashv (dualNumScale R u x) (dualNumScale R u y) :=
  Prod.ext (dualNumScale_pair_mul R u x.1 y.1) (dualNumScale_pair_mul R u x.2 y.1)

theorem dualNumScale_map_vdash (u : R) (x y : (R × R) × (R × R)) :
    dualNumScale R u ((stdDualNumTrialgebra R).vdash x y) =
      (stdDualNumTrialgebra R).vdash (dualNumScale R u x) (dualNumScale R u y) :=
  Prod.ext (dualNumScale_pair_mul R u x.1 y.1) (dualNumScale_pair_mul R u x.1 y.2)

theorem dualNumScale_map_botOp (u : R) (x y : (R × R) × (R × R)) :
    dualNumScale R u ((stdDualNumTrialgebra R).botOp x y) =
      (stdDualNumTrialgebra R).botOp (dualNumScale R u x) (dualNumScale R u y) :=
  Prod.ext (dualNumScale_pair_mul R u x.1 y.1) (dualNumScale_pair_mul R u x.2 y.2)

/-- Yau-twisted dual-number BiHom-associative supertrialgebra parameterized by `u, v : R`. -/
def twistDualNumTrialgebra (u v : R) :
    BiHomSuperTrialgebra R (directProdGrading R (prodGrading R R R) (prodGrading R R R)) :=
  (stdDualNumTrialgebra R).yauTwist
    (isHomogeneous_zero_dualNumScale R u) (isHomogeneous_zero_dualNumScale R v)
    (dualNumScale_comp_comm R u v) (dualNumScale_map_dashv R u) (dualNumScale_map_vdash R u)
    (dualNumScale_map_botOp R u) (dualNumScale_map_dashv R v) (dualNumScale_map_vdash R v)
    (dualNumScale_map_botOp R v)

@[simp, grind =] theorem twistDualNumTrialgebra_dashv_apply (u v : R) (x y : (R × R) × (R × R)) :
    (twistDualNumTrialgebra R u v).dashv x y =
      (stdDualNumTrialgebra R).dashv (dualNumScale R u x) (dualNumScale R v y) := by
  exact AssocSuperTrialgebra.yauTwist_dashv_apply _ _ _ _ _ _ _ _ _ _ x y
@[simp, grind =] theorem twistDualNumTrialgebra_vdash_apply (u v : R) (x y : (R × R) × (R × R)) :
    (twistDualNumTrialgebra R u v).vdash x y =
      (stdDualNumTrialgebra R).vdash (dualNumScale R u x) (dualNumScale R v y) := by
  exact AssocSuperTrialgebra.yauTwist_vdash_apply _ _ _ _ _ _ _ _ _ _ x y
@[simp, grind =] theorem twistDualNumTrialgebra_botOp_apply (u v : R) (x y : (R × R) × (R × R)) :
    (twistDualNumTrialgebra R u v).botOp x y =
      (stdDualNumTrialgebra R).botOp (dualNumScale R u x) (dualNumScale R v y) := by
  exact AssocSuperTrialgebra.yauTwist_botOp_apply _ _ _ _ _ _ _ _ _ _ x y
@[simp, grind =] theorem twistDualNumTrialgebra_gamma (u v : R) :
    (twistDualNumTrialgebra R u v).gamma = dualNumScale R u := by
  exact AssocSuperTrialgebra.yauTwist_gamma _ _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem twistDualNumTrialgebra_xi (u v : R) :
    (twistDualNumTrialgebra R u v).xi = dualNumScale R v := by
  exact AssocSuperTrialgebra.yauTwist_xi _ _ _ _ _ _ _ _ _ _

/-- `twistDualNumTrialgebra R u v` is multiplicative for all `u, v : R`. -/
theorem isMultiplicative_twistDualNumTrialgebra (u v : R) :
    (twistDualNumTrialgebra R u v).IsMultiplicative :=
  (stdDualNumTrialgebra R).isMultiplicative_yauTwist _ _ _ _ _ _ _ _ _

/-- Purely even BiHom-associative superalgebra structure on `R × R` with `γ = ξ = id`. -/
def prodBiHomSuperAlgebra : BiHomSuperAlgebra R (purelyEvenGrading R (R × R)) where
  mul := LinearMap.mk₂ R (fun x y ↦ x * y) add_mul smul_mul_assoc mul_add mul_smul_comm
  even_mul i j _ _ hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      simp_all
  gamma := LinearMap.id; xi := LinearMap.id
  even_gamma := TauCeti.LinearMap.isHomogeneous_id _
  even_xi := TauCeti.LinearMap.isHomogeneous_id _
  gamma_comp_xi := rfl
  mul_assoc_bihom _ _ _ := mul_assoc _ _ _

@[simp, grind =] theorem prodBiHomSuperAlgebra_mul_apply (x y : R × R) :
    (prodBiHomSuperAlgebra R).mul x y = x * y := by rfl
@[simp, grind =] theorem prodBiHomSuperAlgebra_gamma :
    (prodBiHomSuperAlgebra R).gamma = LinearMap.id := by rfl
@[simp, grind =] theorem prodBiHomSuperAlgebra_xi :
    (prodBiHomSuperAlgebra R).xi = LinearMap.id := by rfl

/-- `RotaBaxter.fstProjProd R` is a weight-`-1` Rota–Baxter operator on
`prodBiHomSuperAlgebra R`. -/
theorem isRotaBaxterOp_fstProjProd :
    (prodBiHomSuperAlgebra R).IsRotaBaxterOp (-1 : R) (RotaBaxter.fstProjProd R) := by
  rw [BiHomSuperAlgebra.isRotaBaxterOp_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, rfl, rfl, fun d v ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · simp
    · simp only [mem_purelyEvenGrading_one_iff] at hx; simp [hx]
  · simp only [prodBiHomSuperAlgebra_mul_apply]
    exact RotaBaxter.isRotaBaxterOperator_fstProjProd R d v

/-- Projection onto the even dual-number coordinates `((a₀, a₁), (b₀, b₁)) ↦ ((a₀, 0), (b₀, 0))`. -/
def dualNumEvenProj : ((R × R) × (R × R)) →ₗ[R] ((R × R) × (R × R)) where
  toFun x := ((x.1.1, 0), (x.2.1, 0))
  map_add' _ _ := Prod.ext (Prod.ext rfl (add_zero 0).symm) (Prod.ext rfl (add_zero 0).symm)
  map_smul' r _ := Prod.ext (Prod.ext rfl (smul_zero r).symm) (Prod.ext rfl (smul_zero r).symm)

@[simp, grind =] theorem dualNumEvenProj_apply (x : (R × R) × (R × R)) :
    dualNumEvenProj R x = ((x.1.1, 0), (x.2.1, 0)) := by rfl

/-- `dualNumEvenProj R` is an averaging operator on `twistDualNumTrialgebra R u v`. -/
theorem isAveragingOp_dualNumEvenProj (u v : R) :
    (twistDualNumTrialgebra R u v).IsAveragingOp (dualNumEvenProj R) := by
  rw [BiHomSuperTrialgebra.isAveragingOp_iff]
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_,
    LinearMap.ext fun _ ↦ by ext <;> simp, LinearMap.ext fun _ ↦ by ext <;> simp,
    fun _ _ ↦ ⟨by ext <;> simp, by ext <;> simp⟩,
    fun _ _ ↦ ⟨by ext <;> simp, by ext <;> simp⟩,
    fun _ _ ↦ ⟨by ext <;> simp, by ext <;> simp⟩⟩
  rw [mem_directProdGrading_iff] at hx
  rw [add_zero, mem_directProdGrading_iff]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> simp_all

end DualNumWitness

section RationalWitness
/-- `((0, 1), (0, 0))` lies in the odd piece of the dual-number product grading over `ℚ`. -/
theorem witnessOdd_mem_directProdGrading :
    (((0 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ))) ∈
      directProdGrading ℚ (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ) 1 := by simp

/-- The odd element `((0, 1), (0, 0))` is nonzero over `ℚ`. -/
theorem witnessOdd_ne_zero : (((0 : ℚ), (1 : ℚ)), ((0 : ℚ), (0 : ℚ))) ≠ 0 := by
  intro h; have h1 := congrArg (fun x ↦ x.1.2) h; norm_num at h1

/-- In `twistDualNumTrialgebra ℚ 2 3`, `dashv ≠ vdash`. -/
theorem dashv_ne_vdash_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).dashv ≠ (twistDualNumTrialgebra ℚ 2 3).vdash := by
  intro h
  have hval := LinearMap.congr_fun (LinearMap.congr_fun h (((1 : ℚ), 0), (0, 0))) ((1, 0), (1, 0))
  have h2 := congrArg (fun x ↦ x.2.1) hval; simp at h2

/-- In `twistDualNumTrialgebra ℚ 2 3`, `vdash ≠ botOp`. -/
theorem vdash_ne_botOp_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).vdash ≠ (twistDualNumTrialgebra ℚ 2 3).botOp := by
  intro h
  have hval := LinearMap.congr_fun (LinearMap.congr_fun h (((1 : ℚ), 0), (0, 0))) ((1, 0), (1, 0))
  have h2 := congrArg (fun x ↦ x.2.1) hval; simp at h2

/-- In `twistDualNumTrialgebra ℚ 2 3`, `dashv ≠ botOp`. -/
theorem dashv_ne_botOp_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).dashv ≠ (twistDualNumTrialgebra ℚ 2 3).botOp := by
  intro h
  have hval := LinearMap.congr_fun (LinearMap.congr_fun h (((1 : ℚ), 0), (1, 0))) ((0, 0), (1, 0))
  have h2 := congrArg (fun x ↦ x.2.1) hval; simp at h2

/-- In `twistDualNumTrialgebra ℚ 2 3`, `gamma ≠ xi`. -/
theorem gamma_ne_xi_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).gamma ≠ (twistDualNumTrialgebra ℚ 2 3).xi := by
  intro h
  have h1 := congrArg (fun x ↦ x.1.2) (LinearMap.congr_fun h (((0 : ℚ), 1), (0, 0)))
  norm_num at h1

/-- In `twistDualNumTrialgebra ℚ 2 3`, `gamma ≠ LinearMap.id`. -/
theorem gamma_ne_id_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).gamma ≠ LinearMap.id := by
  intro h
  have h1 := congrArg (fun x ↦ x.1.2) (LinearMap.congr_fun h (((0 : ℚ), 1), (0, 0)))
  norm_num at h1

/-- In `twistDualNumTrialgebra ℚ 2 3`, `xi ≠ LinearMap.id`. -/
theorem xi_ne_id_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).xi ≠ LinearMap.id := by
  intro h
  have h1 := congrArg (fun x ↦ x.1.2) (LinearMap.congr_fun h (((0 : ℚ), 1), (0, 0)))
  norm_num at h1

/-- In `twistDualNumTrialgebra ℚ 2 3`, `gamma` is surjective. -/
theorem surjective_gamma_twistDualNumTrialgebra :
    Function.Surjective (twistDualNumTrialgebra ℚ 2 3).gamma := fun y ↦
  ⟨((y.1.1, y.1.2 / 2), (y.2.1, y.2.2 / 2)), by ext <;> simp <;> ring⟩

/-- In `twistDualNumTrialgebra ℚ 2 3`, `xi` is surjective. -/
theorem surjective_xi_twistDualNumTrialgebra :
    Function.Surjective (twistDualNumTrialgebra ℚ 2 3).xi := fun y ↦
  ⟨((y.1.1, y.1.2 / 3), (y.2.1, y.2.2 / 3)), by ext <;> simp <;> ring⟩

/-- In `twistDualNumTrialgebra ℚ 2 3`, `gamma` is bijective. -/
theorem bijective_gamma_twistDualNumTrialgebra :
    Function.Bijective (twistDualNumTrialgebra ℚ 2 3).gamma :=
  ⟨fun _ _ h ↦ by
      have h1 := congrArg (fun z ↦ z.1) h; have h2 := congrArg (fun z ↦ z.2) h
      ext <;> simp_all,
   surjective_gamma_twistDualNumTrialgebra⟩

/-- In `twistDualNumTrialgebra ℚ 2 3`, `xi` is bijective. -/
theorem bijective_xi_twistDualNumTrialgebra :
    Function.Bijective (twistDualNumTrialgebra ℚ 2 3).xi :=
  ⟨fun _ _ h ↦ by
      have h1 := congrArg (fun z ↦ z.1) h; have h2 := congrArg (fun z ↦ z.2) h
      ext <;> simp_all,
   surjective_xi_twistDualNumTrialgebra⟩

/-- Every element annihilating `((1, 0), (1, 0))` under `(twistDualNumTrialgebra ℚ 2 3).botOp`
on the right is `0`. -/
theorem eq_zero_of_botOp_one_zero_twistDualNumTrialgebra {x : (ℚ × ℚ) × (ℚ × ℚ)}
    (h : (twistDualNumTrialgebra ℚ 2 3).botOp x (((1 : ℚ), 0), (1, 0)) = 0) : x = 0 := by
  simp only [twistDualNumTrialgebra_botOp_apply, stdDualNumTrialgebra_botOp_apply,
    dualNumScale_apply, dualNumMul_apply, mul_one, mul_zero, smul_eq_mul,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
  rcases h with ⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩
  ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith

/-- `twistDualNumTrialgebra ℚ 2 3` is multiplicative. -/
theorem isMultiplicative_twistDualNumTrialgebra_rat :
    (twistDualNumTrialgebra ℚ 2 3).IsMultiplicative :=
  isMultiplicative_twistDualNumTrialgebra ℚ 2 3

/-- On `twistDualNumTrialgebra ℚ 2 3`, `dualNumEvenProj ℚ` is a nontrivial averaging operator
(`≠ 0` and `≠ id`), whereas `dualNumScale ℚ 2` is not an averaging operator. -/
theorem witness_averagingOp_twistDualNumTrialgebra :
    (twistDualNumTrialgebra ℚ 2 3).IsAveragingOp (dualNumEvenProj ℚ) ∧
      dualNumEvenProj ℚ ≠ 0 ∧ dualNumEvenProj ℚ ≠ LinearMap.id ∧
      ¬ (twistDualNumTrialgebra ℚ 2 3).IsAveragingOp (dualNumScale ℚ 2) := by
  refine ⟨isAveragingOp_dualNumEvenProj ℚ 2 3, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (fun z ↦ z.1.1) (LinearMap.congr_fun h (((1 : ℚ), 0), (0, 0)))
    norm_num at h1
  · have h1 := congrArg (fun z ↦ z.1.2) (LinearMap.congr_fun h (((0 : ℚ), 1), (0, 0)))
    norm_num at h1
  · have h1 := congrArg (fun z ↦ z.1.2)
      (((BiHomSuperTrialgebra.isAveragingOp_iff.mp h).2.2.2.1
        (((0 : ℚ), 1), (0, 0)) (((1 : ℚ), 0), (0, 0))).1)
    norm_num [twistDualNumTrialgebra_dashv_apply, stdDualNumTrialgebra_dashv_apply,
      dualNumScale_apply, dualNumMul_apply] at h1

end RationalWitness

end Papers.arxiv_2404_12112
