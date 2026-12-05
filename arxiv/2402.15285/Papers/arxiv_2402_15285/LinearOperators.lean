module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Sommer, Robert Gruhlke, Max Kirstein,
   Martin Eigel, Claudia Schillings, "Generative Modelling with Tensor Train approximations of
   Hamilton--Jacobi--Bellman equations", arXiv:2402.15285 (v1),
   https://arxiv.org/abs/2402.15285v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2402_15285/README.md. -/
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2402_15285.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! # FTT Legendre Projection and Linear HJB Operators on Tensor-Train Spaces
Section 3.0 (`03_TTs.tex`, lines 73–89), Section 3.1 (Lemmas 3.1–3.2), and Appendix E.1 of
`arXiv:2402.15285v1` under standard Lean axioms.
* Main results: `exists_polyEval_hypercube_linearEquiv`, `l2LegendreCoeff`, `fttL2LegendreTT`,
  `exists_contDiff_fttRep_of_admitsFTTRep_hypercube`, `admitsFTTRep_hjbLin_hypercube`,
  `admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep`, `admitsTTWithRanks_discreteLinOp`,
  `admitsFTTRep_hypercube_polyEval_iff_admitsTTWithRanks`, `fttRankGapFunc`, `laplaceSumFTTRep`.
* Erratum (`03_TTs.tex` lines 83–86, `arXiv:2402.15285v1`): nonzero slice integrals for $\alpha
  \le n_i$ do not imply $\bm{r}=\overline{\bm{r}}$ outside `polySpace` (`fttRankGapFunc`). -/
@[expose] public section
namespace Papers.arxiv_2402_15285
open Finset Matrix ContDiff MeasureTheory TensorTrain
local notation "iL(" i ")" => Fin.mk (Fin.val i) (Nat.lt_succ_of_le (Nat.le_of_lt (Fin.is_lt i)))
local notation "iR(" i ")" => Fin.mk (Fin.val i + 1) (Nat.succ_lt_succ (Fin.is_lt i))
local notation "zFin(" h ")" => Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one (Eq.symm h))
local notation "f0(" d ")" => Fin.mk 0 (Nat.zero_lt_succ d)
local notation "fd(" d ")" => Fin.mk d (Nat.lt_succ_self d)
local notation "CoreM(" r ", " i ")" => Matrix (Fin (r iL(i))) (Fin (r iR(i))) ℝ
local notation "H(" a ", " b ")" => hypercube a b
local notation "sRank(" r ")" => scaleBondRank 2 r
local notation "piS(" S ")" => Set.univ.pi S
local notation "oLeg" => orthonormalLegendre
/-! ### 1. Finite-Point Evaluation Bases and Compact-Interval Derivative Agreement -/
/-- Point-evaluation linear map `v ↦ fun j ↦ v.1 (pts j)` on `V : Submodule ℝ (S → ℝ)`. -/
def evalSubmoduleLinearMap {S : Type*} (V : Submodule ℝ (S → ℝ)) {m : ℕ} (pts : Fin m → S) :
    V →ₗ[ℝ] (Fin m → ℝ) := { toFun v j := v.1 (pts j), map_add' _ _ := rfl, map_smul' _ _ := rfl }
@[simp] theorem evalSubmoduleLinearMap_apply {S : Type*} (V : Submodule ℝ (S → ℝ)) {m : ℕ} (pts :
  Fin m → S) (v : V) (j : Fin m) : evalSubmoduleLinearMap V pts v j = v.1 (pts j) := rfl
private lemma exists_surj_eval {S : Type*} (V : Submodule ℝ (S → ℝ)) [FiniteDimensional ℝ V] : ∀
  {m : ℕ}, m ≤ Module.finrank ℝ V → ∃ p : Fin m → S, Function.Surjective (evalSubmoduleLinearMap V
  p)
  | 0, _ => ⟨Fin.elim0, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
  | m + 1, hm => by
    obtain ⟨pts, hsurj⟩ := exists_surj_eval V (Nat.le_of_succ_le hm); let L :=
      evalSubmoduleLinearMap V pts
    have hker : LinearMap.ker L ≠ ⊥ := fun h ↦ by
      have hrn := LinearMap.finrank_range_add_finrank_ker L; rw [LinearMap.range_eq_top.mpr hsurj,
        finrank_top, Module.finrank_fin_fun, h, finrank_bot] at hrn; omega
    obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker; obtain ⟨s₀, hs₀⟩ :=
      Function.ne_iff.mp (Subtype.coe_ne_coe.mpr hw_ne); refine ⟨Fin.snoc (α := fun _ ↦ S) pts s₀,
      fun y ↦ ?_⟩; obtain ⟨v₀, hv₀⟩ := hsurj (Fin.init y); refine ⟨v₀ + ((y (Fin.last m) - v₀.1
      s₀) / w.1 s₀) • w, funext fun j ↦ Fin.lastCases ?_ ?_ j⟩
    · simp only [evalSubmoduleLinearMap_apply, Fin.snoc_last, Submodule.coe_add, smul_eq_mul,
        Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply]; rw [div_mul_cancel₀ _ hs₀,
        add_sub_cancel]
    · intro i; simp [show w.1 (pts i) = 0 from congr_fun (LinearMap.mem_ker.mp hw_ker) i, show
        v₀.1 (pts i) = y i.castSucc from congr_fun hv₀ i]
theorem exists_eval_linearEquiv {S : Type*} (V : Submodule ℝ (S → ℝ)) [FiniteDimensional ℝ V] : ∃
  pts : Fin (Module.finrank ℝ V) → S, Function.Bijective (evalSubmoduleLinearMap V pts) := by
  obtain ⟨pts, hsurj⟩ := exists_surj_eval V le_rfl; have hrn :=
    LinearMap.finrank_range_add_finrank_ker (evalSubmoduleLinearMap V pts);
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at hrn; exact ⟨pts,
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)), hsurj⟩
theorem exists_polyEval_hypercube_linearEquiv {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n
  : Fin d → ℕ) : ∃ (m : ℕ) (pts : Fin m → Fin d → ℝ), (∀ j, pts j ∈ H(a, b)) ∧ ∃ e : (((i : Fin d)
  → Fin (n i + 1)) → ℝ) ≃ₗ[ℝ] (Fin m → ℝ), ∀ A j, e A j = polyEval a b n A (pts j) := by
  let rMap : (((i : Fin d) → Fin (n i + 1)) → ℝ) →ₗ[ℝ] (↥H(a, b) → ℝ) :=
    { toFun A x := polyEval a b n A x.1, map_add' A B := funext fun x ↦ polyEval_add a b n A B x.1
      map_smul' c A := funext fun x ↦ polyEval_smul a b n c A x.1 }
  have hinj : Function.Injective rMap := fun A B hAB ↦ (polyEval_eq_on_hypercube_iff hab n A B).mp
    fun x hx ↦ congr_fun hAB ⟨x, hx⟩; obtain ⟨pts, hbij⟩ := exists_eval_linearEquiv
    (LinearMap.range rMap); exact ⟨_, fun j ↦ (pts j).1, fun j ↦ (pts j).2,
    (LinearEquiv.ofInjective rMap hinj).trans (LinearEquiv.ofBijective (evalSubmoduleLinearMap _
    pts) hbij), fun _ _ ↦ rfl⟩
theorem deriv_eqOn_Icc_of_contDiff_one {a₀ b₀ : ℝ} (hab : a₀ < b₀) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff
  ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) (heq : Set.EqOn g₁ g₂ (Set.Icc a₀ b₀)) : Set.EqOn (deriv g₁)
  (deriv g₂) (Set.Icc a₀ b₀) := closure_Ioo hab.ne ▸ (show Set.EqOn (deriv g₁) (deriv g₂) (Set.Ioo
  a₀ b₀) from fun _ hs ↦ Filter.EventuallyEq.deriv_eq <| Filter.eventuallyEq_of_mem (Ioo_mem_nhds
  hs.1 hs.2) fun _ hu ↦ heq (Set.Ioo_subset_Icc_self hu)).closure hg₁.continuous_deriv_one
  hg₂.continuous_deriv_one
theorem deriv_deriv_eqOn_Icc_of_contDiff_two {a₀ b₀ : ℝ} (hab : a₀ < b₀) {g₁ g₂ : ℝ → ℝ} (hg₁ :
  ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) (heq : Set.EqOn g₁ g₂ (Set.Icc a₀ b₀)) : Set.EqOn
  (deriv (deriv g₁)) (deriv (deriv g₂)) (Set.Icc a₀ b₀) := deriv_eqOn_Icc_of_contDiff_one hab
  (ContDiff.deriv' (n := 1) hg₁) (ContDiff.deriv' (n := 1) hg₂) (deriv_eqOn_Icc_of_contDiff_one
  hab (hg₁.of_le (by norm_num)) (hg₂.of_le (by norm_num)) heq)
/-! ### 2. Smooth and Continuous FTT Core Extraction and Coordinate Derivatives -/
namespace FTTRep
variable {d : ℕ} {r : Fin (d + 1) → ℕ}
theorem prefixMat_update_of_ge (F : FTTRep d r) (k : ℕ) (hk : k ≤ d) {i : Fin d} (hki : k ≤ i.1)
    (x : Fin d → ℝ) (s : ℝ) : F.prefixMat k hk (Function.update x i s) = F.prefixMat k hk x :=
  F.prefixMat_eq_of_eq_lt k hk fun _ _ ↦ by rw [Function.update_of_ne (by rintro rfl; omega)]
theorem suffixMat_update_of_lt (F : FTTRep d r) (k : ℕ) (hk : k ≤ d) {i : Fin d} (hik : i.1 < k)
    (x : Fin d → ℝ) (s : ℝ) : F.suffixMat k hk (Function.update x i s) = F.suffixMat k hk x :=
  F.suffixMat_eq_of_eq_ge k hk fun _ _ ↦ by rw [Function.update_of_ne (by rintro rfl; omega)]
theorem contDiff_prefixMat {k : ℕ∞ω} (F : FTTRep d r)
    (hF : ∀ (i : Fin d) α β, ContDiff ℝ k fun s ↦ F.cores i s α β) :
    ∀ (m : ℕ) (hm : m ≤ d) α β, ContDiff ℝ k fun x ↦ F.prefixMat m hm x α β
  | 0, _, _, _ => by simp only [prefixMat_zero]; exact contDiff_const
  | m + 1, hm, α, β => by
    rw [show (fun x ↦ F.prefixMat (m + 1) hm x α β) = fun x ↦ ∑ γ, F.prefixMat m
      (Nat.le_of_succ_le hm) x α γ * F.cores ⟨m, hm⟩ (x ⟨m, hm⟩) γ β from
      funext fun _ ↦ by rw [prefixMat_succ, Matrix.mul_apply]]
    exact ContDiff.sum fun γ _ ↦ (F.contDiff_prefixMat hF m (Nat.le_of_succ_le hm) α γ).mul ((hF
      ⟨m, hm⟩ γ β).comp (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) ⟨m, hm⟩))
private lemma deriv_mul_core_mul (F : FTTRep d r) (i : Fin d) (x : Fin d → ℝ) (M : ℝ → CoreM(r,
  i)) (M' : CoreM(r, i)) (t : ℝ) (hM : ∀ α β, HasDerivAt (fun s ↦ M s α β) (M' α β) t) (α₀ β₀) :
  deriv (fun s ↦ (F.prefixMat i.1 i.2.le x * M s * F.suffixMat (i.1 + 1) i.2 x) α₀ β₀) t =
  (F.prefixMat i.1 i.2.le x * M' * F.suffixMat (i.1 + 1) i.2 x) α₀ β₀ := by
  have hexp (N : CoreM(r, i)) : (F.prefixMat i.1 i.2.le x * N * F.suffixMat (i.1 + 1) i.2 x) α₀ β₀
      = ∑ α, ∑ β, F.prefixMat i.1 i.2.le x α₀ α * N α β * F.suffixMat (i.1 + 1) i.2 x β β₀ := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [hexp]; exact (HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun β _ ↦ ((hM α
    β).const_mul _).mul_const _).deriv
theorem deriv_prefixMat_update (F : FTTRep d r) (hF : ∀ (j : Fin d) α β, ContDiff ℝ 1 fun s ↦
  F.cores j s α β) (i : Fin d) (x : Fin d → ℝ) (t : ℝ) (α₀ : Fin (r f0(d))) (β₀ : Fin (r fd(d))) :
  deriv (fun s ↦ F.prefixMat d le_rfl (Function.update x i s) α₀ β₀) t = (F.prefixMat i.1 i.2.le
  x * Matrix.of (fun α β ↦ deriv (fun u ↦ F.cores i u α β) t) * F.suffixMat (i.1 + 1) i.2 x) α₀
  β₀ := by
  rw [show (fun s ↦ F.prefixMat d le_rfl (Function.update x i s) α₀ β₀) = fun s ↦ (F.prefixMat i.1
    i.2.le x * F.cores i s * F.suffixMat (i.1 + 1) i.2 x) α₀ β₀ from funext fun s ↦ by
      rw [← F.prefixMat_mul_core_mul_suffixMat i (Function.update x i s), Function.update_self,
        F.prefixMat_update_of_ge i.1 i.2.le le_rfl x s,
        F.suffixMat_update_of_lt (i.1 + 1) i.2 (Nat.lt_succ_self i.1) x s]]
  exact F.deriv_mul_core_mul i x (F.cores i) _ t (fun α β ↦ ((contDiff_one_iff_deriv.mp (hF i α
    β)).1 t).hasDerivAt) α₀ β₀
theorem deriv_deriv_prefixMat_update (F : FTTRep d r) (hF : ∀ (j : Fin d) α β, ContDiff ℝ 2 fun s
  ↦ F.cores j s α β) (i : Fin d) (x : Fin d → ℝ) (t : ℝ) (α₀ : Fin (r f0(d))) (β₀ : Fin (r fd(d)))
  : deriv (deriv fun s ↦ F.prefixMat d le_rfl (Function.update x i s) α₀ β₀) t = (F.prefixMat i.1
  i.2.le x * Matrix.of (fun α β ↦ deriv (deriv fun u ↦ F.cores i u α β) t) * F.suffixMat (i.1 + 1)
  i.2 x) α₀ β₀ := by
  rw [show deriv (fun s ↦ F.prefixMat d le_rfl (Function.update x i s) α₀ β₀) = fun s ↦
    (F.prefixMat i.1 i.2.le x * Matrix.of (fun α β ↦ deriv (fun u ↦ F.cores i u α β) s) *
    F.suffixMat (i.1 + 1) i.2 x) α₀ β₀ from funext fun s ↦ F.deriv_prefixMat_update (fun j α β ↦
    (hF j α β).of_le (by norm_num)) i x s α₀ β₀]; exact F.deriv_mul_core_mul i x _ _ t (fun α β ↦
    ((hF i α β).differentiable_deriv_two t).hasDerivAt) α₀ β₀
end FTTRep
theorem contDiff_update_coord {d : ℕ} {k : ℕ∞ω} (x : Fin d → ℝ) (i : Fin d) :
    ContDiff ℝ k (fun s : ℝ ↦ Function.update x i s) := contDiff_pi' fun j ↦ by
  by_cases hji : j = i
  · subst hji; simp only [Function.update_self]; exact contDiff_id
  · simp only [Function.update_of_ne hji]; exact contDiff_const
private abbrev snocR {m : ℕ} (u : Fin m → ℝ) (s : ℝ) := Fin.snoc (α := fun _ ↦ ℝ) u s
private abbrev initRank {d} (r : Fin (d + 2) → ℕ) (j : Fin (d + 1)) := r ⟨j.1, by omega⟩
private lemma contDiff_snocR {m} {k : ℕ∞ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Fin m → ℝ} {g : E → ℝ} (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun a ↦ snocR (f a) (g a)) :=
  contDiff_pi' fun j ↦ Fin.lastCases (motive := fun j ↦ ContDiff ℝ k fun a ↦ snocR (f a) (g a) j)
    (by simpa only [snocR, Fin.snoc_last] using hg) (fun i ↦ by
      rw [show (fun a ↦ snocR (f a) (g a) i.castSucc) = (fun u : Fin m → ℝ ↦ u i) ∘ f from funext
        fun a ↦ Fin.snoc_castSucc (α := fun _ ↦ ℝ) (g a) (f a) i]
      exact (contDiff_apply ℝ _ i).comp hf) j
private def snocFTTRep {d} {r : Fin (d + 2) → ℕ} (F₀ : FTTRep d (initRank r)) (C : ℝ → Matrix
  (Fin (r ⟨d, Nat.lt_succ_of_lt (Nat.lt_succ_self d)⟩)) (Fin (r fd(d + 1))) ℝ) : FTTRep (d + 1) r
  where cores := fun ⟨iv, _⟩ s ↦ if hi : iv < d then F₀.cores ⟨iv, hi⟩ s else
          by have hid : iv = d := (by omega); subst iv; exact C s
private lemma prefixMat_snocR {d : ℕ} {r : Fin (d + 2) → ℕ} (F₁ : FTTRep (d + 1) r) (F₀ : FTTRep d
  (initRank r)) (h : ∀ (i : Fin d) t, F₁.cores i.castSucc t = F₀.cores i t) (u : Fin d → ℝ) (s :
  ℝ) : F₁.prefixMat (d + 1) le_rfl (snocR u s) = F₀.prefixMat d le_rfl u * F₁.cores fd(d) s := by
  have hlt (p) (hp : p ≤ d) : F₁.prefixMat p (Nat.le_succ_of_le hp) (snocR u s) =
      F₀.prefixMat p hp u := by
    induction p with
    | zero => rfl
    | succ p ih => rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_succ, ih (Nat.le_of_succ_le hp),
        show snocR u s ⟨p, Nat.lt_succ_of_lt hp⟩ = u ⟨p, hp⟩ from
          Fin.snoc_castSucc (α := fun _ ↦ ℝ) s u ⟨p, hp⟩]; exact congr_arg _ (h ⟨p, hp⟩ _)
  rw [FTTRep.prefixMat_succ, hlt d le_rfl, show snocR u s fd(d) = s from Fin.snoc_last (α := fun _
    ↦ ℝ) s u]
private lemma sum_fin_dite_lt {q R : ℕ} (hq : q ≤ R) (f : Fin q → ℝ) : (∑ γ : Fin R, if hγ : γ.1 <
  q then f ⟨γ.1, hγ⟩ else 0) = ∑ j : Fin q, f j := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hq)) (Finset.subset_univ _)
    (fun γ _ hnot ↦ by simp [show ¬ (γ.1 < q) from fun hlt ↦ hnot (Finset.mem_image.mpr
      ⟨⟨γ.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)]),
    Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hq h]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
private lemma exists_contDiff_sub {k : ℕ∞ω} : ∀ (d : ℕ) (_ : 0 < d) (S : Fin d → Set ℝ) (_ : ∀ i,
  (S i).Nonempty) (r : Fin (d + 1) → ℕ) (hr0 : r 0 = 1) (F : FTTRep d r) (q : ℕ) (hq : q ≤ r
  fd(d)) (g : Fin q → (Fin d → ℝ) → ℝ) (_ : ∀ j, ContDiff ℝ k (g j)) (_ : ∀ j, (fun x : ↥(piS(S))
  ↦ g j x.1) ∈ Submodule.span ℝ (Set.range fun δ (x : ↥(piS(S))) ↦ F.prefixMat d le_rfl x.1
  zFin(hr0) δ)), ∃ F' : FTTRep d r, (∀ (i : Fin d) α β, ContDiff ℝ k fun s ↦ F'.cores i s α β) ∧ ∀
  x ∈ piS(S), ∀ j : Fin q, F'.prefixMat d le_rfl x zFin(hr0) (Fin.castLE hq j) = g j x
  | 0, hd, _, _, _, _, _, _, _, _, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, _, _, r, _, _, q, _, g, hg, _ => by
    let F' : FTTRep 1 r := snocFTTRep ⟨fun i ↦ Fin.elim0 i⟩ fun s ↦ Matrix.of fun _ β ↦
      if hβ : β.1 < q then g ⟨β.1, hβ⟩ (fun _ ↦ s) else 0
    refine ⟨F', fun ⟨iv, _⟩ _ β ↦ ?_, fun x _ j ↦ ?_⟩
    · obtain rfl : iv = 0 := (by omega); simp only [F', snocFTTRep, Nat.lt_irrefl, ↓reduceDIte,
        Matrix.of_apply]; split_ifs
      exacts [(hg _).comp (contDiff_pi' fun _ ↦ contDiff_id), contDiff_const]
    · rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul]; simp only [F',
        snocFTTRep, Nat.lt_irrefl, ↓reduceDIte, Matrix.of_apply, Fin.val_castLE, j.2]; exact
        congr_arg (g j) (funext fun i ↦ congr_arg x (Subsingleton.elim 0 i))
  | m + 2, _, S, hS, r, hr0, F, q, _, g, hg, hmem => by
    let S' : Fin (m + 1) → Set ℝ := fun i ↦ S i.castSucc; let K' := Set.univ.pi S'; let F₀ :
      FTTRep (m + 1) (initRank r) := ⟨fun i s ↦ F.cores i.castSucc s⟩; let φ (δ : Fin (initRank r
      fd(m + 1))) (u : ↥K') : ℝ := F₀.prefixMat (m + 1) le_rfl u.1 zFin(hr0) δ; let U :=
      Submodule.span ℝ (Set.range φ)
    have hsm {u} (hu : u ∈ K') {s} (hs : s ∈ S (Fin.last (m + 1))) : snocR u s ∈ piS(S) :=
      fun p _ ↦ Fin.lastCases (motive := fun p ↦ snocR _ _ p ∈ S p)
        (by rw [snocR, Fin.snoc_last]; exact hs)
        (fun i ↦ by rw [snocR, Fin.snoc_castSucc]; exact hu i trivial) p
    let hsl : ↥(S (Fin.last (m + 1))) × Fin q → ↥K' → ℝ := fun p u ↦ g p.2 (snocR u.1 p.1.1); let
      V := Submodule.span ℝ (Set.range hsl)
    have hV_le : V ≤ U := Submodule.span_le.mpr <| by
      rintro _ ⟨⟨⟨s, hs⟩, j⟩, rfl⟩; obtain ⟨c, hc⟩ :=
        Finsupp.mem_span_range_iff_exists_finsupp.mp (hmem j)
      rw [show hsl (⟨s, hs⟩, j) = ∑ δ ∈ c.support, ∑ γ, (c δ * F.cores fd(m + 1) s γ δ) • φ γ by
        ext ⟨u, hu⟩; have hcu := congr_fun hc ⟨snocR u s, hsm hu hs⟩; simp only [Finsupp.sum,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsl, φ, prefixMat_snocR F F₀ (fun _ _ ↦
          rfl) u s, Matrix.mul_apply, Finset.mul_sum] at hcu ⊢
        rw [← hcu]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨γ, rfl⟩)
    have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (Set.finite_range φ); have
      : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hV_le; let q' := Module.finrank
      ℝ V; obtain ⟨pu, hbij⟩ := exists_eval_linearEquiv V; have hq' : q' ≤ initRank r fd(m + 1) :=
      (Submodule.finrank_mono hV_le).trans ((finrank_range_le_card φ).trans_eq (Fintype.card_fin
      _)); let e_u : V ≃ₗ[ℝ] (Fin q' → ℝ) := LinearEquiv.ofBijective (evalSubmoduleLinearMap V pu)
      hbij; choose c hc using fun i : Fin q' ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp
      (e_u.symm (Pi.single i 1)).2; let g₀ (i : Fin q') (u : Fin (m + 1) → ℝ) := ∑ p ∈ (c
      i).support, c i p * g p.2 (snocR u p.1.1); have hg₀ (i) : ContDiff ℝ k (g₀ i) :=
      ContDiff.sum fun p _ ↦ contDiff_const.mul ((hg p.2).comp (contDiff_snocR contDiff_id
      contDiff_const))
    have hg_eq (i) : (fun u : ↥K' ↦ g₀ i u.1) = (e_u.symm (Pi.single i 1)).1 := funext fun u ↦ by
      simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hsl, g₀] using
        congr_fun (hc i) u
    obtain ⟨G, hGs, hGe⟩ := exists_contDiff_sub (m + 1) (Nat.succ_pos m) S' (fun i ↦ hS
      i.castSucc) (initRank r) hr0 F₀ q' hq' g₀ hg₀ fun i ↦ hg_eq i ▸ hV_le (e_u.symm (Pi.single i
      1)).2; let C : ℝ → Matrix (Fin (initRank r fd(m + 1))) (Fin (r fd(m + 2))) ℝ := fun s ↦
      Matrix.of fun α β ↦ if hα : α.1 < q' then if hβ : β.1 < q then g ⟨β.1, hβ⟩ (snocR (pu ⟨α.1,
      hα⟩).1 s) else 0 else 0; refine ⟨snocFTTRep G C, fun ⟨iv, _⟩ α β ↦ ?_, fun x hx j ↦ ?_⟩
    · by_cases hi : iv < m + 1
      · simpa only [snocFTTRep, hi, ↓reduceDIte] using hGs ⟨iv, hi⟩ α β
      · obtain rfl : iv = m + 1 := (by omega)
        simp only [snocFTTRep, Nat.lt_irrefl, ↓reduceDIte, C, Matrix.of_apply]; split_ifs
        exacts [(hg _).comp (contDiff_snocR contDiff_const contDiff_id), contDiff_const,
          contDiff_const]
    · let u := Fin.init x; let s := x (Fin.last (m + 1)); have hu : u ∈ K' := fun i _ ↦ hx
        i.castSucc trivial; have hs : s ∈ S (Fin.last (m + 1)) := hx (Fin.last (m + 1)) trivial
      rw [show x = snocR u s from (Fin.snoc_init_self x).symm, prefixMat_snocR (snocFTTRep G C) G
        (fun i _ ↦ by simp only [snocFTTRep, Fin.val_castSucc, i.2, ↓reduceDIte]) u s]
      simp only [snocFTTRep, Nat.lt_irrefl, ↓reduceDIte, Matrix.mul_apply]
      rw [(Finset.sum_congr rfl fun γ _ ↦ by
          simp only [C, Matrix.of_apply, Fin.val_castLE, j.2, ↓reduceDIte]; split_ifs
          exacts [rfl, mul_zero _]).trans (sum_fin_dite_lt hq' fun i ↦
          G.prefixMat (m + 1) le_rfl u zFin(hr0) (Fin.castLE hq' i) * g j (snocR (pu i).1 s))]
      let w : V := ⟨hsl (⟨s, hs⟩, j), Submodule.subset_span ⟨(⟨s, hs⟩, j), rfl⟩⟩
      have hw := congr_fun (congr_arg Subtype.val (show w = ∑ i : Fin q', e_u w i •
        e_u.symm (Pi.single i 1) from e_u.injective <| by
          rw [map_sum]; ext i; simp [Pi.single_apply, mul_ite])) ⟨u, hu⟩
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hw; rw [show g j (snocR u s) = w.1 ⟨u, hu⟩ from rfl, hw]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hGe u hu i, show g₀ i u = (e_u.symm (Pi.single i 1)).1 ⟨u, hu⟩ from congr_fun (hg_eq
          i) ⟨u, hu⟩, mul_comm]; rfl
theorem exists_contDiff_fttRep_pi {d : ℕ} {S : Fin d → Set ℝ} (hS : ∀ i, (S i).Nonempty) {r : Fin
  (d + 1) → ℕ} {k : ℕ∞ω} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ k f) (hadm : AdmitsFTTRep (piS(S))
  r f) : ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r), (∀ (i : Fin d) α β,
  ContDiff ℝ k fun s ↦ F.cores i s α β) ∧ ∀ x ∈ piS(S), F.prefixMat d le_rfl x zFin(hr0) zFin(hrd)
  = f x := by
  obtain ⟨hr0, hrd, F₀, hF₀⟩ := hadm; rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨hr0, hrd, F₀, fun i ↦ Fin.elim0 i, hF₀⟩
  · obtain ⟨F, hFs, hFeq⟩ := exists_contDiff_sub d hd S hS r hr0 F₀ 1 (hrd.symm ▸ le_rfl) (fun _ ↦
      f) (fun _ ↦ hf) fun _ ↦ Submodule.subset_span ⟨zFin(hrd), funext fun x ↦ hF₀ x.1 x.2⟩; exact
      ⟨hr0, hrd, F, hFs, fun x hx ↦ hFeq x hx 0⟩
theorem exists_contDiff_fttRep_of_admitsFTTRep_univ {d : ℕ} {r : Fin (d + 1) → ℕ} {k : ℕ∞ω} {f :
  (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ k f) (hadm : AdmitsFTTRep Set.univ r f) : ∃ (hr0 : r 0 = 1)
  (hrd : r (Fin.last d) = 1) (F : FTTRep d r), (∀ (i : Fin d) α β, ContDiff ℝ k fun s ↦ F.cores i
  s α β) ∧ ∀ x : Fin d → ℝ, F.prefixMat d le_rfl x zFin(hr0) zFin(hrd) = f x := by
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ := exists_contDiff_fttRep_pi (S := fun _ ↦ Set.univ) (fun _ ↦
    ⟨0, trivial⟩) hf (hadm.anti_set fun _ _ ↦ trivial); exact ⟨hr0, hrd, F, hFs, fun x ↦ hFeq x
    fun _ _ ↦ trivial⟩
theorem exists_contDiff_fttRep_of_admitsFTTRep_hypercube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i
  ≤ b i) {r : Fin (d + 1) → ℕ} {k : ℕ∞ω} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ k f) (hadm :
  AdmitsFTTRep H(a, b) r f) : ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r), (∀ (i
  : Fin d) α β, ContDiff ℝ k fun s ↦ F.cores i s α β) ∧ ∀ x ∈ H(a, b), F.prefixMat d le_rfl x
  zFin(hr0) zFin(hrd) = f x :=
  exists_contDiff_fttRep_pi (fun i ↦ Set.nonempty_Icc.mpr (hab i)) hf hadm
theorem exists_continuousOn_fttRep_of_admitsFTTRep_hypercube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i,
  a i ≤ b i) {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f H(a, b)) (hadm :
  AdmitsFTTRep H(a, b) r f) : ∃ (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F : FTTRep d r), (∀ (i
  : Fin d) α β, ContinuousOn (fun s ↦ F.cores i s α β) (Set.Icc (a i) (b i))) ∧ ∀ x ∈ H(a, b),
  F.prefixMat d le_rfl x zFin(hr0) zFin(hrd) = f x := by
  let cl : (Fin d → ℝ) → Fin d → ℝ := fun x i ↦ max (a i) (min (b i) (x i))
  have hcl : ∀ x ∈ H(a, b), cl x = x := fun x hx ↦ funext fun i ↦ by
    have hi := mem_hypercube_iff.mp hx i; simp [cl, min_eq_right hi.2, max_eq_right hi.1]
  have hcont : ContDiff ℝ 0 (f ∘ cl) := contDiff_zero.mpr <| hf.comp_continuous (continuous_pi fun
    i ↦ continuous_const.max (continuous_const.min (continuous_apply i))) fun _ ↦
    mem_hypercube_iff.mpr fun i ↦ ⟨le_max_left _ _, max_le (hab i) (min_le_left _ _)⟩; obtain
    ⟨hr0, hrd, F₀, hF₀⟩ := hadm; obtain ⟨_, _, F, hFc, hFeq⟩ :=
    exists_contDiff_fttRep_of_admitsFTTRep_hypercube hab hcont ⟨hr0, hrd, F₀, fun x hx ↦ (hF₀ x
    hx).trans (congr_arg f (hcl x hx)).symm⟩; exact ⟨hr0, hrd, F, fun i α β ↦ (contDiff_zero.mp
    (hFc i α β)).continuousOn, fun x hx ↦ (hFeq x hx).trans (congr_arg f (hcl x hx))⟩
/-! ### 3. FTT-to-TT $L^2(K)$ Legendre Projection and Rank Comparison -/
private def toFTTRep {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (T : TTDecomposition d m r ℝ)
  (idx : (i : Fin d) → Fin (m i)) : FTTRep d r := ⟨fun i _ ↦ T.slice i (idx i)⟩
private lemma ttPref_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (T : TTDecomposition d m r
  ℝ) (idx : (i : Fin d) → Fin (m i)) : ∀ k (hk : k ≤ d), T.prefixMat k hk idx = (toFTTRep T
  idx).prefixMat k hk 0
  | 0, _ => by rw [TTDecomposition.prefixMat_zero, FTTRep.prefixMat_zero]
  | k + 1, hk => by rw [TTDecomposition.prefixMat_succ, FTTRep.prefixMat_succ,
      ttPref_eq T idx k (Nat.le_of_succ_le hk)]; rfl
private abbrev skelDim {d : ℕ} (r : Fin (d + 1) → ℕ) (i : Fin d) : ℕ := r iL(i) * r iR(i)
private def skeletonTT {d : ℕ} (r : Fin (d + 1) → ℕ) : TTDecomposition d (skelDim r) r ℝ where
  cores _ α s β := if finProdFinEquiv (α, β) = s then 1 else 0
private def fttBasis {d : ℕ} {r : Fin (d + 1) → ℕ} (G : FTTRep d r) (i : Fin d) (s : Fin (skelDim
  r i)) (t : ℝ) := G.cores i t (finProdFinEquiv.symm s).1 (finProdFinEquiv.symm s).2
private lemma fttEval_skeletonTT {d : ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last
  d))] (G : FTTRep d r) (x : Fin d → ℝ) : G.eval x = ∑ idx, (skeletonTT r).eval idx * ∏ i : Fin d,
  fttBasis G i (idx i) (x i) := by
  have hpref (k) (hk : k ≤ d) :
      G.prefixMat k hk x = fttPrefixMat (fttBasis G) (skeletonTT r) k hk x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [FTTRep.prefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hk)]; congr 1; ext α β
      simp [fttCoreSlice_apply, skeletonTT, fttBasis, -finProdFinEquiv_symm_apply]
  rw [FTTRep.eval_def, hpref d le_rfl, ← fttEval_def, fttEval_eq_sum_eval_mul_prod]
/-- Tensor of $L^2(K)$ orthonormal Legendre expansion coefficients $\int_K f p_{\bm{\alpha}}$. -/
noncomputable def l2LegendreCoeff {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ)
  (α : (i : Fin d) → Fin (n i + 1)) : ℝ := ∫ x in H(a, b), f x * tensorLegendre a b (fun i ↦ (α
  i).1) x
theorem l2LegendreCoeff_def {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (f : (Fin d → ℝ) → ℝ) (α :
  (i : Fin d) → Fin (n i + 1)) : l2LegendreCoeff a b n f α = ∫ x in H(a, b), f x * tensorLegendre
  a b (fun i ↦ (α i).1) x := rfl
/-- Discrete TT obtained by integrating each FTT core against univariate Legendre polynomials. -/
noncomputable def fttL2LegendreTT {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
  (F : FTTRep d r) : TTDecomposition d (fun i ↦ n i + 1) r ℝ where
  cores i α idx β := ∫ s in Set.Icc (a i) (b i), F.cores i s α β * oLeg (a i) (b i) idx.1 s
theorem fttL2LegendreTT_eval {d : ℕ} {a b : Fin d → ℝ} (n : Fin d → ℕ) {r : Fin (d + 1) → ℕ}
  [NeZero (r 0)] [NeZero (r (Fin.last d))] (F : FTTRep d r) (hF : ∀ i p q, ContinuousOn (fun s ↦
  F.cores i s p q) (Set.Icc (a i) (b i))) {f : (Fin d → ℝ) → ℝ} (hf : ∀ x ∈ H(a, b), F.eval x = f
  x) : (fttL2LegendreTT a b n F).eval = l2LegendreCoeff a b n f := by
  ext α; rw [TTDecomposition.eval_def, ttPref_eq, ← FTTRep.eval_def, fttEval_skeletonTT,
    l2LegendreCoeff_def]
  have hcongr : (∫ x in H(a, b), f x * tensorLegendre a b (fun i ↦ (α i).1) x) =
      ∫ x in H(a, b), ∑ idx, (skeletonTT r).eval idx * ∏ i : Fin d, fttBasis F i (idx i) (x i) *
        oLeg (a i) (b i) (α i).1 (x i) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ by
      rw [← hf x hx, fttEval_skeletonTT, Finset.sum_mul, tensorLegendre_def]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc, Finset.prod_mul_distrib]
  rw [hcongr, integral_finsetSum Finset.univ fun idx _ ↦ ?_]
  · refine Finset.sum_congr rfl fun idx _ ↦ ?_; rw [integral_const_mul]; congr 1; rw [show (volume
      : Measure (Fin d → ℝ)).restrict H(a, b) = Measure.pi fun i : Fin d ↦ (volume : Measure
      ℝ).restrict (Set.Icc (a i) (b i)) from hypercube_def a b ▸ Measure.restrict_pi_pi _ _,
      integral_fintype_prod_eq_prod (f := fun i s ↦ fttBasis F i (idx i) s * oLeg (a i) (b i) (α
      i).1 s)]; exact Finset.prod_congr rfl fun i _ ↦ TTDecomposition.slice_apply _ _ _ _ _
  · rw [show (fun x : Fin d → ℝ ↦ (skeletonTT r).eval idx * ∏ i : Fin d,
        fttBasis F i (idx i) (x i) * oLeg (a i) (b i) (α i).1 (x i)) = fun x ↦
        (skeletonTT r).eval idx * (∏ i : Fin d, fun y : Fin d → ℝ ↦ fttBasis F i (idx i) (y i) *
        oLeg (a i) (b i) (α i).1 (y i)) x by ext; simp]
    exact ((Finset.prod_induction _ (fun g : (Fin d → ℝ) → ℝ ↦ ContinuousOn g H(a, b)) (fun _ _ h₁
      h₂ ↦ h₁.mul h₂) continuousOn_const fun i _ ↦ ((hF i _ _).comp (continuous_apply
      i).continuousOn fun _ hx ↦ mem_hypercube_iff.mp hx i).mul ((continuous_orthonormalLegendre _
      _ _).comp (continuous_apply i)).continuousOn).integrableOn_compact (isCompact_univ_pi fun _
      ↦ isCompact_Icc)).const_mul _
theorem admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a
  i ≤ b i) (n : Fin d → ℕ) {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f H(a,
  b)) (hadm : AdmitsFTTRep H(a, b) r f) : AdmitsTTWithRanks r (l2LegendreCoeff a b n f) := by
  obtain ⟨hr0, hrd, F, hFc, hFeq⟩ := exists_continuousOn_fttRep_of_admitsFTTRep_hypercube hab hf
    hadm; have : NeZero (r 0) := ⟨by omega⟩; have : NeZero (r (Fin.last d)) := ⟨by omega⟩; exact
    (admitsTTWithRanks_iff_eval r _).mpr ⟨hr0, hrd, fttL2LegendreTT a b n F, fttL2LegendreTT_eval
    n F hFc hFeq⟩
theorem le_of_hasTTRank_l2LegendreCoeff_of_admitsFTTRep {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i
  ≤ b i) (n : Fin d → ℕ) {r_tt r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f
  H(a, b)) (hadm : AdmitsFTTRep H(a, b) r f) (hrank : HasTTRank r_tt (l2LegendreCoeff a b n f)) (k
  : Fin (d + 1)) : r_tt k ≤ r k := le_of_hasTTRank_of_admitsTTWithRanks hrank
  (admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep hab n hf hadm) k
@[simp] theorem l2LegendreCoeff_polyEval {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin
  d → ℕ) (C : ((i : Fin d) → Fin (n i + 1)) → ℝ) : l2LegendreCoeff a b n (polyEval a b n C) = C :=
  funext (integral_polyEval_mul_tensorLegendre hab n C)
theorem polyEval_l2LegendreCoeff_of_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
  (n : Fin d → ℕ) {f : (Fin d → ℝ) → ℝ} (hf : f ∈ polySpace a b n) : polyEval a b n
  (l2LegendreCoeff a b n f) = f := by
  obtain ⟨C, rfl⟩ := mem_polySpace_iff.mp hf; rw [l2LegendreCoeff_polyEval hab]
theorem admitsFTTRep_polyEval_of_admitsTTWithRanks {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (K :
  Set (Fin d → ℝ)) {r : Fin (d + 1) → ℕ} {C : ((i : Fin d) → Fin (n i + 1)) → ℝ} (hC :
  AdmitsTTWithRanks r C) : AdmitsFTTRep K r (polyEval a b n C) := by
  obtain ⟨hr0, hrd, T, hT⟩ := (admitsTTWithRanks_def r C).mp hC; have : NeZero (r 0) := ⟨by omega⟩
  have : NeZero (r (Fin.last d)) := ⟨by omega⟩; let Φ := fun (i : Fin d) (α : Fin (n i + 1))
    (s : ℝ) ↦ oLeg (a i) (b i) α.1 s; let F : FTTRep d r := ⟨fun i s ↦ fttCoreSlice Φ T i s⟩
  have hpref (k) (hk : k ≤ d) (x) : F.prefixMat k hk x = fttPrefixMat Φ T k hk x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [FTTRep.prefixMat_succ, fttPrefixMat_succ, ih (Nat.le_of_succ_le hk)]
  refine ⟨hr0, hrd, F, fun x _ ↦ ?_⟩; rw [hpref d le_rfl x, ← fttEval_def, fttEval_eq_polyEval,
    show T.eval = C from funext fun α ↦ (TTDecomposition.eval_def T α).trans (hT α)]
theorem admitsFTTRep_hypercube_polyEval_iff_admitsTTWithRanks {d : ℕ} {a b : Fin d → ℝ} (hab : ∀
  i, a i < b i) (n : Fin d → ℕ) {r : Fin (d + 1) → ℕ} (C : ((i : Fin d) → Fin (n i + 1)) → ℝ) :
  AdmitsFTTRep H(a, b) r (polyEval a b n C) ↔ AdmitsTTWithRanks r C := ⟨fun hadm ↦
  l2LegendreCoeff_polyEval hab n C ▸ admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep (fun i ↦
  (hab i).le) n (contDiff_zero.mp (ContDiff.sum (𝕜 := ℝ) fun _ _ ↦ contDiff_const.mul
  (contDiff_zero.mpr (continuous_tensorLegendre a b _)))).continuousOn hadm,
  admitsFTTRep_polyEval_of_admitsTTWithRanks a b n H(a, b)⟩
local notation "leg1" => oLeg (-1) 1
local notation "K2" => H(fun _ : Fin 2 ↦ -1, fun _ ↦ 1)
local notation "legCoeff2(" m ")" => l2LegendreCoeff (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ m)
/-- Bivariate degree-$2$ Legendre sum with minimal FTT rank $![1,2,1]$ and TT rank $![1,1,1]$. -/
noncomputable def fttRankGapFunc (x : Fin 2 → ℝ) : ℝ := (leg1 0 (x 0) + leg1 1 (x 0)) * (leg1 0 (x
  1) + leg1 1 (x 1)) + leg1 2 (x 0) * leg1 2 (x 1)
/-- Explicit smooth $1 \times 2$ and $2 \times 1$ polynomial FTT cores for `fttRankGapFunc`. -/
noncomputable def fttRankGapRep : FTTRep 2 ![1, 2, 1] where
  cores _ s := Matrix.of fun α β ↦ if α.1 + β.1 = 0 then leg1 0 s + leg1 1 s else leg1 2 s
private lemma gap_int (k m : ℕ) : (∫ s in Set.Icc (-1 : ℝ) 1, (if k = 0 then leg1 0 s + leg1 1 s
  else leg1 2 s) * leg1 m s) = if k = 0 then (if 0 = m then 1 else 0) + (if 1 = m then 1 else 0)
  else if 2 = m then 1 else 0 := by
  have hab : (-1 : ℝ) < 1 := (by norm_num); by_cases hk : k = 0 <;> simp only [hk, ↓reduceIte]
  · simp_rw [add_mul]; have hi (j : ℕ) : IntegrableOn (fun s ↦ leg1 j s * leg1 m s) (Set.Icc (-1)
      1) := ((continuous_orthonormalLegendre _ _ j).mul (continuous_orthonormalLegendre _ _
      m)).integrableOn_Icc; rw [integral_add (hi 0) (hi 1), integral_orthonormalLegendre_mul hab,
      integral_orthonormalLegendre_mul hab]
  · exact integral_orthonormalLegendre_mul hab 2 m
private lemma gap_pref (x : Fin 2 → ℝ) (z0 zd) : fttRankGapRep.prefixMat 2 le_rfl x z0 zd =
  fttRankGapFunc x := by
  have hz0 : z0.1 = 0 := Nat.lt_one_iff.mp (by simpa using z0.2); have h2 : (![1, 2, 1] : Fin 3 →
    ℕ) ⟨1, by omega⟩ = 2 := rfl; have hzd : zd.1 = 0 := Nat.lt_one_iff.mp (by simpa using zd.2)
  rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul,
    Matrix.mul_apply, ← (finCongr h2).symm.sum_comp, Fin.sum_univ_two]; simp only [fttRankGapRep,
    Matrix.of_apply, hz0, hzd, zero_add, add_zero, finCongr_symm_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, fttRankGapFunc, Fin.isValue]; rfl
private lemma gap_coeff_eq (m : ℕ) (α : Fin 2 → Fin (m + 1)) : legCoeff2(m) fttRankGapFunc α =
  ((if 0 = (α 0).1 then 1 else 0) + (if 1 = (α 0).1 then 1 else 0)) * ((if 0 = (α 1).1 then 1 else
  0) + (if 1 = (α 1).1 then 1 else 0)) + (if 2 = (α 0).1 then 1 else 0) * (if 2 = (α 1).1 then 1
  else 0) := by
  have : NeZero (![1, 2, 1] 0) := ⟨by simp⟩; have : NeZero (![1, 2, 1] (Fin.last 2)) := ⟨by simp⟩
  have hcont (i : Fin 2) (p q) :
      ContinuousOn (fun s ↦ fttRankGapRep.cores i s p q) (Set.Icc (-1 : ℝ) 1) := by
    simp only [fttRankGapRep, Matrix.of_apply]; split_ifs
    exacts [((continuous_orthonormalLegendre _ _ 0).add (continuous_orthonormalLegendre _ _
      1)).continuousOn, (continuous_orthonormalLegendre _ _ 2).continuousOn]
  have hev : ∀ x ∈ K2, fttRankGapRep.eval x = fttRankGapFunc x := fun x _ ↦ gap_pref x _ _
  have h2 : (![1, 2, 1] : Fin 3 → ℕ) ⟨1, by omega⟩ = 2 := by simp
  rw [← congr_fun (fttL2LegendreTT_eval (fun _ ↦ m) fttRankGapRep hcont hev) α,
    TTDecomposition.eval_def, TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, ← (finCongr
    h2).symm.sum_comp, Fin.sum_univ_two]; simp only [TTDecomposition.slice_apply, fttL2LegendreTT,
    fttRankGapRep, Matrix.of_apply, finCongr_symm_apply, Fin.val_cast, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Fin.val_zero, Fin.val_one, zero_add, add_zero, gap_int, ↓reduceIte, one_ne_zero]
theorem fttRankGapRep_integrated_core_ne_zero (i : Fin 2) (α : Fin 2) : (Matrix.of fun p q ↦ ∫ s
  in Set.Icc (-1 : ℝ) 1, fttRankGapRep.cores i s p q * leg1 α.1 s) ≠ 0 := fun h ↦ by
  fin_cases i <;>
  · have h00 := congr_fun (congr_fun h ⟨0, by simp⟩) ⟨0, by simp⟩
    simp only [Matrix.of_apply, Matrix.zero_apply, fttRankGapRep, zero_add, gap_int, ↓reduceIte]
      at h00; fin_cases α <;> norm_num at h00
theorem l2LegendreCoeff_fttRankGapFunc : (legCoeff2(1) fttRankGapFunc = fun _ ↦ 1) ∧ HasTTRank
  ![1, 1, 1] (legCoeff2(1) fttRankGapFunc) ∧ ¬ HasTTRank ![1, 2, 1] (legCoeff2(1) fttRankGapFunc)
  := by
  have heval : legCoeff2(1) fttRankGapFunc = fun _ ↦ 1 := by
    ext α; rw [gap_coeff_eq]; have := (α 0).2; have := (α 1).2
    rcases hp0 : (α 0).1 with _ | _ | _ <;> rcases hp1 : (α 1).1 with _ | _ | _ <;> try omega
    all_goals norm_num
  have h111 : HasTTRank ![1, 1, 1] (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) := by
    rw [show (![1, 1, 1] : Fin 3 → ℕ) = fun _ ↦ 1 by ext k; fin_cases k <;> simp,
      show (fun _ : Fin 2 → Fin 2 ↦ (1 : ℝ)) = Matrix.outerProd
        (fun (_ : Fin 2) (_ : Fin 2) ↦ (1 : ℝ)) by ext; simp [Matrix.outerProd_apply]]
    exact hasTTRank_outerProd fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0)
      (by simpa [Matrix.outerProd_apply] using congr_fun h fun _ ↦ 0)
  exact ⟨heval, heval ▸ h111, heval ▸ fun h121 ↦ by
    have := congr_fun (hasTTRank_unique h121 h111) 1; simp at this⟩
theorem admitsFTTRep_fttRankGapFunc : AdmitsFTTRep K2 ![1, 2, 1] fttRankGapFunc ∧ ¬ AdmitsFTTRep
  K2 ![1, 1, 1] fttRankGapFunc := by
  refine ⟨⟨by simp, by simp, fttRankGapRep, fun x _ ↦ gap_pref x _ _⟩, fun hadm1 ↦ ?_⟩
  rw [show (![1, 1, 1] : Fin 3 → ℕ) = fun _ : Fin 3 ↦ (1 : ℕ) by
    ext k; fin_cases k <;> simp] at hadm1
  let p (k : ℕ) (i : Fin 2) : Continuous fun x : Fin 2 → ℝ ↦ leg1 k (x i) :=
    (continuous_orthonormalLegendre (-1) 1 k).comp (continuous_apply i); have hcont : ContinuousOn
    fttRankGapFunc K2 := (((p 0 0).add (p 1 0)).mul ((p 0 1).add (p 1 1)) |>.add ((p 2 0).mul (p 2
    1))).continuousOn
  obtain ⟨_, _, T, hT⟩ := (admitsTTWithRanks_def (fun _ : Fin 3 ↦ (1 : ℕ)) _).mp <|
    admitsTTWithRanks_l2LegendreCoeff_of_admitsFTTRep (fun _ ↦ by norm_num) (fun _ ↦ 2) hcont
      hadm1; let C₂ := legCoeff2(2) fttRankGapFunc
  have hTprod (α : Fin 2 → Fin 3) : C₂ α = T.slice 0 (α 0) ⟨0, Nat.zero_lt_one⟩
      ⟨0, Nat.zero_lt_one⟩ * T.slice 1 (α 1) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by
    have h := (hT α).symm; rwa [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
      TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply, Fintype.sum_unique] at h
  have hdet : C₂ ![0, 0] * C₂ ![2, 2] = C₂ ![0, 2] * C₂ ![2, 0] := by
    rw [hTprod ![0, 0], hTprod ![2, 2], hTprod ![0, 2], hTprod ![2, 0]];
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp only [C₂, gap_coeff_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_two] at hdet; norm_num at hdet
/-! ### 4. Block-Bidiagonal Laplace-Like FTT Sum and Continuous Linear HJB Rank Bound -/
theorem scaleBondRank_two_sub_lt {d : ℕ} {r : Fin (d + 1) → ℕ} {k : Fin (d + 1)} (h0 : k.1 ≠ 0)
  (hd : k.1 ≠ d) {v : ℕ} (hv : v < sRank(r) k) : v - r k < r k := by
  have := hv.trans_eq (scaleBondRank_interior 2 r h0 hd); omega
/-- Block-bidiagonal core matrix with bond rank `scaleBondRank 2 r` for Laplace-like sums. -/
def laplaceBlockCore {d : ℕ} {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (i : Fin d) (A B : CoreM(r, i)) : CoreM(sRank(r), i) := Matrix.of fun α β ↦
  if hi0 : i.1 = 0 then
    have hz0 : 0 < r iL(i) :=
      (Fin.ext hi0 : (iL(i) : Fin (d + 1)) = 0).symm ▸ hr0.symm ▸ Nat.zero_lt_one
    if hid : i.1 + 1 = d then B ⟨0, hz0⟩ ⟨0,
      (Fin.ext hid : (iR(i) : Fin (d + 1)) = Fin.last d).symm ▸ hrd.symm ▸ Nat.zero_lt_one⟩
    else if hβ : β.1 < r iR(i) then B ⟨0, hz0⟩ ⟨β.1, hβ⟩
    else A ⟨0, hz0⟩ ⟨β.1 - r iR(i), scaleBondRank_two_sub_lt (by simp) hid β.2⟩
  else if hid : i.1 + 1 = d then
    have hzd : 0 < r iR(i) :=
      (Fin.ext hid : (iR(i) : Fin (d + 1)) = Fin.last d).symm ▸ hrd.symm ▸ Nat.zero_lt_one
    if hα : α.1 < r iL(i) then A ⟨α.1, hα⟩ ⟨0, hzd⟩
    else B ⟨α.1 - r iL(i), scaleBondRank_two_sub_lt hi0 (Nat.ne_of_lt i.2) α.2⟩ ⟨0, hzd⟩
  else if hα : α.1 < r iL(i) then (if hβ : β.1 < r iR(i) then A ⟨α.1, hα⟩ ⟨β.1, hβ⟩ else 0)
  else have hα' := scaleBondRank_two_sub_lt hi0 (Nat.ne_of_lt i.2) α.2
    if hβ : β.1 < r iR(i) then B ⟨_, hα'⟩ ⟨β.1, hβ⟩
    else A ⟨_, hα'⟩ ⟨β.1 - r iR(i), scaleBondRank_two_sub_lt (by simp) hid β.2⟩
/-- Laplace-like Functional Tensor Train sum of bond rank `scaleBondRank 2 r`. -/
def laplaceSumFTTRep {d : ℕ} {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) (F :
  FTTRep d r) (G : (i : Fin d) → ℝ → CoreM(r, i)) : FTTRep d sRank(r) where
  cores i s := laplaceBlockCore hr0 hrd i (F.cores i s) (G i s)
private def lapRow {d : ℕ} {r : Fin (d + 1) → ℕ} (F : FTTRep d r)
    (G : (i : Fin d) → ℝ → CoreM(r, i)) (x : Fin d → ℝ) :
    (k : ℕ) → (hk : k ≤ d) → Matrix (Fin (r f0(d))) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) ℝ
  | 0, _ => 0
  | k + 1, hk => lapRow F G x k (Nat.le_of_succ_le hk) * F.cores ⟨k, hk⟩ (x ⟨k, hk⟩) +
      F.prefixMat k (Nat.le_of_succ_le hk) x * G ⟨k, hk⟩ (x ⟨k, hk⟩)
private lemma lapRow_mul_suf {d : ℕ} {r : Fin (d + 1) → ℕ} (F : FTTRep d r) (G : (i : Fin d) → ℝ →
  CoreM(r, i)) (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ d) : lapRow F G x k hk * F.suffixMat k hk x = ∑ j
  ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < k), F.prefixMat j.1 j.2.le x * G j (x j) *
  F.suffixMat (j.1 + 1) j.2 x := by
  induction k with
  | zero => rw [lapRow, Matrix.zero_mul]; exact (Finset.sum_eq_zero fun _ hj ↦ by simp at hj).symm
  | succ k ih =>
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ j.1 < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin d ↦ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [lapRow, Matrix.add_mul, Matrix.mul_assoc, ← F.suffixMat_of_lt k hk x,
      ih (Nat.le_of_succ_le hk), hfilt, Finset.sum_insert (show (⟨k, hk⟩ : Fin d) ∉ _ by simp)]
    exact add_comm _ _
theorem laplaceSumFTTRep_prefixMat_last {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1)
  (hrd : r (Fin.last d) = 1) (F : FTTRep d r) (G : (i : Fin d) → ℝ → CoreM(r, i)) (x : Fin d → ℝ)
  : (laplaceSumFTTRep hr0 hrd F G).prefixMat d le_rfl x zFin(scaleBondRank_zero 2 r)
  zFin(scaleBondRank_last 2 r) = ∑ i : Fin d, (F.prefixMat i.1 i.2.le x * G i (x i) * F.suffixMat
  (i.1 + 1) i.2 x) zFin(hr0) zFin(hrd) := by
  let L := laplaceSumFTTRep hr0 hrd F G; let z0 : Fin (r f0(d)) := zFin(hr0); let zd : Fin (r
    fd(d)) := zFin(hrd); let z0s : Fin (sRank(r) f0(d)) := zFin(scaleBondRank_zero 2 r); let zds :
    Fin (sRank(r) fd(d)) := zFin(scaleBondRank_last 2 r)
  suffices hfull : L.prefixMat d le_rfl x z0s zds = lapRow F G x d le_rfl z0 zd by
    have hsum := congr_fun (congr_fun (lapRow_mul_suf F G x d le_rfl) z0) zd
    rw [F.suffixMat_last, Matrix.mul_one, show Finset.univ.filter (fun j : Fin d ↦ j.1 < d) =
      Finset.univ by ext j; simp, Matrix.sum_apply] at hsum; exact hfull.trans hsum
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd) with hd1 | hd2
  · subst hd1; rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul]; simp only [L,
      laplaceSumFTTRep, laplaceBlockCore, Matrix.of_apply, ↓reduceDIte, lapRow,
      FTTRep.prefixMat_zero, Matrix.zero_mul, Matrix.one_mul, zero_add]; rfl
  · have hinv (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d) (β : Fin (sRank(r) ⟨k, Nat.lt_succ_of_lt hk⟩)) :
        L.prefixMat k hk.le x z0s β = if hβ : β.1 < r ⟨k, Nat.lt_succ_of_le hk.le⟩ then
          lapRow F G x k hk.le z0 ⟨β.1, hβ⟩ else F.prefixMat k hk.le x z0
          ⟨β.1 - r ⟨k, Nat.lt_succ_of_le hk.le⟩, scaleBondRank_two_sub_lt (k := ⟨k, _⟩)
            (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)) (Nat.ne_of_lt hk) β.2⟩ := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rw [FTTRep.prefixMat_succ, FTTRep.prefixMat_zero, Matrix.one_mul];
            simp only [L, laplaceSumFTTRep, laplaceBlockCore, Matrix.of_apply, ↓reduceDIte,
            Nat.ne_of_lt hk, lapRow, FTTRep.prefixMat_succ, FTTRep.prefixMat_zero,
            Matrix.zero_mul, Matrix.one_mul, zero_add]; rfl
        · have hklt : k < d := Nat.lt_of_succ_lt hk; have hkne_d : k + 1 ≠ d := Nat.ne_of_lt hk
          have hsc : sRank(r) ⟨k, Nat.lt_succ_of_le hklt.le⟩ = r ⟨k, Nat.lt_succ_of_le hklt.le⟩ +
            r ⟨k, Nat.lt_succ_of_le hklt.le⟩ :=
              (scaleBondRank_interior 2 r hk0 (Nat.ne_of_lt hklt)).trans (two_mul _)
          rw [FTTRep.prefixMat_succ, Matrix.mul_apply, ← (finCongr hsc).symm.sum_comp,
            Fin.sum_univ_add]; simp_rw [ih (Nat.pos_of_ne_zero hk0) hklt _]
          by_cases hβ : β.1 < r ⟨k + 1, Nat.lt_succ_of_le hk.le⟩
          · simp only [hβ, ↓reduceDIte, lapRow, Matrix.add_apply, Matrix.mul_apply]; congr 1 <;>
              exact Finset.sum_congr rfl fun _ _ ↦ by
                simp [L, laplaceSumFTTRep, laplaceBlockCore, finCongr, hk0, hkne_d, hβ]
          · simp only [hβ, ↓reduceDIte, FTTRep.prefixMat_succ, Matrix.mul_apply]
            rw [Finset.sum_eq_zero fun α _ ↦ by simp [L, laplaceSumFTTRep, laplaceBlockCore,
              finCongr, α.2, hk0, hkne_d, hβ], zero_add]
            exact Finset.sum_congr rfl fun _ _ ↦ by
              simp [L, laplaceSumFTTRep, laplaceBlockCore, finCongr, hk0, hkne_d, hβ]
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩; have hmlt := Nat.lt_succ_self (m + 1)
    have hsc : sRank(r) ⟨m + 1, Nat.lt_succ_of_le hmlt.le⟩ = r ⟨m + 1, Nat.lt_succ_of_le hmlt.le⟩
      + r ⟨m + 1, Nat.lt_succ_of_le hmlt.le⟩ :=
        (scaleBondRank_interior 2 r (Nat.succ_ne_zero m) (Nat.ne_of_lt hmlt)).trans (two_mul _)
    rw [FTTRep.prefixMat_succ, Matrix.mul_apply, ← (finCongr hsc).symm.sum_comp, Fin.sum_univ_add,
      lapRow, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]; simp_rw [hinv (m + 1)
      (Nat.succ_pos m) hmlt]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [L, laplaceSumFTTRep, laplaceBlockCore, finCongr, zd]
/-- Corewise Ornstein–Uhlenbeck differential family $\mathcal{D} F_i(s)$. -/
noncomputable def diffFTTCores {d : ℕ} {r : Fin (d + 1) → ℕ} (F : FTTRep d r) (i : Fin d) (s : ℝ)
  : CoreM(r, i) := Matrix.of fun α β ↦ univarDiffOp (fun u ↦ F.cores i u α β) s
theorem hjbLin_fttRep_eq {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1) (hrd : r
  (Fin.last d) = 1) (F : FTTRep d r) (hF : ∀ (i : Fin d) α β, ContDiff ℝ 2 fun s ↦ F.cores i s α
  β) (x : Fin d → ℝ) : (laplaceSumFTTRep hr0 hrd F (diffFTTCores F)).prefixMat d le_rfl x
  zFin(scaleBondRank_zero 2 r) zFin(scaleBondRank_last 2 r) = hjbLin (fun y ↦ F.prefixMat d le_rfl
  y zFin(hr0) zFin(hrd)) x := by
  rw [laplaceSumFTTRep_prefixMat_last hd hr0 hrd F (diffFTTCores F) x,
    hjbLin_eq_sum_univarDiffOp]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [univarDiffOp_def,
    F.deriv_deriv_prefixMat_update hF i x (x i), F.deriv_prefixMat_update (fun j α β ↦ (hF j α
    β).of_le (by norm_num)) i x (x i)]; simp only [diffFTTCores, univarDiffOp_def,
    Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem admitsFTTRep_hjbLin_univ {d : ℕ} (hd : 0 < d) {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ}
  (hf : ContDiff ℝ 2 f) (hadm : AdmitsFTTRep Set.univ r f) : AdmitsFTTRep Set.univ sRank(r)
  (hjbLin f) := by
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ := exists_contDiff_fttRep_of_admitsFTTRep_univ hf hadm
  exact ⟨scaleBondRank_zero 2 r, scaleBondRank_last 2 r, laplaceSumFTTRep hr0 hrd F
    (diffFTTCores F), fun x _ ↦ by rw [hjbLin_fttRep_eq hd hr0 hrd F hFs x, funext hFeq]⟩
theorem admitsFTTRep_hjbLin_hypercube {d : ℕ} (hd : 0 < d) {a b : Fin d → ℝ} (hab : ∀ i, a i < b
  i) {r : Fin (d + 1) → ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (hadm : AdmitsFTTRep H(a,
  b) r f) : AdmitsFTTRep H(a, b) sRank(r) (hjbLin f) := by
  obtain ⟨hr0, hrd, F, hFs, hFeq⟩ := exists_contDiff_fttRep_of_admitsFTTRep_hypercube (fun i ↦
    (hab i).le) hf hadm; let v : (Fin d → ℝ) → ℝ := fun y ↦ F.prefixMat d le_rfl y zFin(hr0)
    zFin(hrd); have hv_sm : ContDiff ℝ 2 v := F.contDiff_prefixMat hFs d le_rfl _ _; refine
    ⟨scaleBondRank_zero 2 r, scaleBondRank_last 2 r, laplaceSumFTTRep hr0 hrd F (diffFTTCores F),
    fun x hx ↦ ?_⟩; rw [hjbLin_fttRep_eq hd hr0 hrd F hFs x]; change hjbLin v x = hjbLin f x;
    rw [hjbLin_eq_sum_univarDiffOp, hjbLin_eq_sum_univarDiffOp]; refine Finset.sum_congr rfl fun i
    _ ↦ ?_; have hgv : ContDiff ℝ 2 (v ∘ Function.update x i) := hv_sm.comp (contDiff_update_coord
    x i); have hgf : ContDiff ℝ 2 (f ∘ Function.update x i) := hf.comp (contDiff_update_coord x i)
  have heq : Set.EqOn (v ∘ Function.update x i) (f ∘ Function.update x i) (Set.Icc (a i) (b i)) :=
    fun s hs ↦ hFeq _ <| mem_hypercube_iff.mpr fun j ↦ by
      obtain rfl | hji := eq_or_ne j i; exacts [by simpa using hs,
        by simpa [hji] using mem_hypercube_iff.mp hx j]
  have hxi : x i ∈ Set.Icc (a i) (b i) := mem_hypercube_iff.mp hx i; rw [univarDiffOp_def,
    univarDiffOp_def, show (fun s ↦ v (Function.update x i s)) = v ∘ Function.update x i from rfl,
    show (fun s ↦ f (Function.update x i s)) = f ∘ Function.update x i from rfl,
    deriv_deriv_eqOn_Icc_of_contDiff_two (hab i) hgv hgf heq hxi, deriv_eqOn_Icc_of_contDiff_one
    (hab i) (hgv.of_le (by norm_num)) (hgf.of_le (by norm_num)) heq hxi]
/-! ### 5. Univariate Differential Matrices and Discrete TT Linear Operator -/
/-- Monomial second-derivative matrix $M_{dd}^i$ on degree `≤ n`. -/
def monomialSecondDerivMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun β α ↦
  if β.1 + 2 = α.1 then ((α.1 * (α.1 - 1) : ℕ) : ℝ) else 0
@[simp] theorem monomialSecondDerivMat_apply (n : ℕ) (β α : Fin (n + 1)) : monomialSecondDerivMat
  n β α = if β.1 + 2 = α.1 then ((α.1 * (α.1 - 1) : ℕ) : ℝ) else 0 := rfl
private lemma deriv_mono (n : ℕ) (c : Fin (n + 1) → ℝ) : deriv (fun s : ℝ ↦ ∑ α : Fin (n + 1), c α
  * s ^ α.1) = fun s ↦ ∑ α, c α * ((α.1 : ℝ) * s ^ (α.1 - 1)) := funext fun s ↦
  (HasDerivAt.fun_sum fun α _ ↦ (hasDerivAt_pow α.1 s).const_mul (c α)).deriv
theorem deriv_deriv_sum_monomial (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) : deriv (deriv fun s : ℝ ↦
  ∑ α : Fin (n + 1), c α * s ^ α.1) x = ∑ β : Fin (n + 1), (monomialSecondDerivMat n *ᵥ c) β * x ^
  β.1 := by
  rw [deriv_mono n c, (HasDerivAt.fun_sum fun α _ ↦ ((hasDerivAt_pow (α.1 - 1) x).const_mul (α.1 :
    ℝ)).const_mul (c α)).deriv]; simp only [Matrix.mulVec, dotProduct,
    monomialSecondDerivMat_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_; by_cases hα : 2 ≤ α.1
  · rw [Finset.sum_eq_single ⟨α.1 - 2, by omega⟩ (fun β _ hne ↦ by
        have hv : β.1 + 2 ≠ α.1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
        simp only [hv, ↓reduceIte, zero_mul]) (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [show (⟨α.1 - 2, by omega⟩ : Fin (n + 1)).1 + 2 = α.1 by dsimp; omega, ↓reduceIte,
      show α.1 - 1 - 1 = α.1 - 2 by omega, Nat.cast_mul]; ring
  · rw [show (α.1 : ℝ) * (((α.1 - 1 : ℕ) : ℝ) * x ^ (α.1 - 1 - 1)) = 0 by
      rcases α with ⟨_ | _ | _, _⟩ <;> simp at hα ⊢, mul_zero]
    refine (Finset.sum_eq_zero fun β _ ↦ ?_).symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), zero_mul, zero_mul]
/-- Monomial Euler operator matrix $M_{xd}^i = \mathrm{diag}(0, 1, \dots, n)$. -/
def monomialEulerMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.diagonal fun α : Fin
  (n + 1) ↦ (α.1 : ℝ)
@[simp] theorem monomialEulerMat_apply (n : ℕ) (β α : Fin (n + 1)) : monomialEulerMat n β α = if β
  = α then (α.1 : ℝ) else 0 := by
  rw [monomialEulerMat, Matrix.diagonal_apply]; split_ifs with h <;> simp [h]
theorem euler_sum_monomial (n : ℕ) (c : Fin (n + 1) → ℝ) (x : ℝ) : x * deriv (fun s : ℝ ↦ ∑ α :
  Fin (n + 1), c α * s ^ α.1) x = ∑ β : Fin (n + 1), (monomialEulerMat n *ᵥ c) β * x ^ β.1 := by
  rw [deriv_mono n c, Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [monomialEulerMat, Matrix.mulVec_diagonal]; rcases α with ⟨_ | _, _⟩
  exacts [by simp, by simp only [Nat.add_sub_cancel, pow_succ]; ring]
/-- Univariate orthonormal Legendre linear HJB matrix $T_{i,n}^{-1}(M_{dd}^i+M_{xd}^i)T_{i,n}$. -/
noncomputable def legendreLinMat (a b : ℝ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (legendreToMonomialMat a b n)⁻¹ * (monomialSecondDerivMat n + monomialEulerMat n) *
  legendreToMonomialMat a b n
theorem legendreLinMat_def (a b : ℝ) (n : ℕ) : legendreLinMat a b n = (legendreToMonomialMat a b
  n)⁻¹ * (monomialSecondDerivMat n + monomialEulerMat n) * legendreToMonomialMat a b n := rfl
local notation "legM(" a ", " b ", " n ")" => legendreLinMat a b n
theorem univarDiffOp_sum_orthonormalLegendre {a b : ℝ} (hab : a < b) (n : ℕ) (c : Fin (n + 1) → ℝ)
  (x : ℝ) : univarDiffOp (fun s ↦ ∑ α : Fin (n + 1), c α * oLeg a b α.1 s) x = ∑ β : Fin (n + 1),
  (legendreLinMat a b n *ᵥ c) β * oLeg a b β.1 x := by
  rw [funext (sum_orthonormalLegendre_eq_sum_monomial hab n c), univarDiffOp_def,
    deriv_deriv_sum_monomial, euler_sum_monomial, ← Finset.sum_add_distrib,
    show (∑ β : Fin (n + 1), ((monomialSecondDerivMat n *ᵥ (legendreToMonomialMat a b n *ᵥ c)) β *
        x ^ β.1 + (monomialEulerMat n *ᵥ (legendreToMonomialMat a b n *ᵥ c)) β * x ^ β.1)) =
      ∑ β : Fin (n + 1), ((monomialSecondDerivMat n + monomialEulerMat n) *ᵥ
        (legendreToMonomialMat a b n *ᵥ c)) β * x ^ β.1 from
      Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.add_mulVec, Pi.add_apply, add_mul],
    sum_monomial_eq_sum_orthonormalLegendre hab n]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [legendreLinMat_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
/-- Single-mode discrete linear HJB operator $\bm{L}_i$ acting along coordinate `i`. -/
noncomputable def discreteLinModeOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d) : (((j :
  Fin d) → Fin (n j + 1)) → ℝ) →ₗ[ℝ] (((j : Fin d) → Fin (n j + 1)) → ℝ) :=
  Matrix.modeEndoLinearMap i (legM(a i, b i, n i))
@[simp] theorem discreteLinModeOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (i : Fin d) (A :
  ((j : Fin d) → Fin (n j + 1)) → ℝ) : discreteLinModeOp a b n i A = Matrix.modeEndo i (legM(a i,
  b i, n i)) A := Matrix.modeEndoLinearMap_apply i _ A
/-- Full discrete linear HJB operator $\bm{L} = \sum_{i=1}^d \bm{L}_i$. -/
noncomputable def discreteLinOp {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) : (((j : Fin d) → Fin (n
  j + 1)) → ℝ) →ₗ[ℝ] (((j : Fin d) → Fin (n j + 1)) → ℝ) := ∑ i : Fin d, discreteLinModeOp a b n i
@[simp] theorem discreteLinOp_apply {d : ℕ} (a b : Fin d → ℝ) (n : Fin d → ℕ) (A : ((j : Fin d) →
  Fin (n j + 1)) → ℝ) : discreteLinOp a b n A = ∑ i : Fin d, discreteLinModeOp a b n i A :=
  LinearMap.sum_apply _ _ _
theorem univarDiffOp_polyEval_update_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) (n : Fin
  d → ℕ) (i : Fin d) (A : ((j : Fin d) → Fin (n j + 1)) → ℝ) (x : Fin d → ℝ) : univarDiffOp (fun s
  ↦ polyEval a b n A (Function.update x i s)) (x i) = polyEval a b n (discreteLinModeOp a b n i A)
  x := by
  let e := Equiv.piSplitAt i (fun j : Fin d ↦ Fin (n j + 1)); let Pr : ((j : {j : Fin d // j ≠ i})
    → Fin (n j.1 + 1)) → ℝ := fun rest ↦ ∏ j ∈ Finset.univ.erase i, oLeg (a j) (b j) (e.symm (0,
    rest) j).1 (x j)
  have hrest (α_i : Fin (n i + 1)) (rest) (s : ℝ) : tensorLegendre a b
      (fun j ↦ (e.symm (α_i, rest) j).1) (Function.update x i s) =
      Pr rest * oLeg (a i) (b i) α_i.1 s := by
    rw [tensorLegendre_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      show e.symm (α_i, rest) i = α_i by simp [e], Function.update_self, mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by simp [e, Equiv.piSplitAt, Finset.ne_of_mem_erase hj]
  let c : Fin (n i + 1) → ℝ := fun α_i ↦ ∑ rest, A (e.symm (α_i, rest)) * Pr rest
  rw [show (fun s ↦ polyEval a b n A (Function.update x i s)) =
      fun s ↦ ∑ α_i : Fin (n i + 1), c α_i * oLeg (a i) (b i) α_i.1 s by
    ext s; rw [polyEval_def, ← e.symm.sum_comp, Fintype.sum_prod_type]; refine Finset.sum_congr
      rfl fun α_i _ ↦ ?_; simp only [c, Finset.sum_mul]
    exact Finset.sum_congr rfl fun rest _ ↦ by rw [hrest α_i rest s, mul_assoc],
    univarDiffOp_sum_orthonormalLegendre (hab i) (n i) c (x i), polyEval_def, ← e.symm.sum_comp,
    Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun β_i _ ↦ ?_
  rw [show (legM(a i, b i, n i) *ᵥ c) β_i * oLeg (a i) (b i) β_i.1 (x i) =
      ∑ rest, (∑ α_i, legM(a i, b i, n i) β_i α_i * A (e.symm (α_i, rest))) *
        (Pr rest * oLeg (a i) (b i) β_i.1 (x i)) by
    simp only [Matrix.mulVec, dotProduct, c, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_; have hxi := hrest β_i rest (x i);
    rw [Function.update_eq_self] at hxi
  rw [← hxi, discreteLinModeOp_apply, Matrix.modeEndo_apply,
    show e.symm (β_i, rest) i = β_i by simp [e]]; congr 1
  exact Finset.sum_congr rfl fun α_i _ ↦ congr_arg₂ _ rfl <| congr_arg A <| funext fun j ↦ by
    obtain rfl | hj := eq_or_ne j i; exacts [by simp [e], by simp [e, Equiv.piSplitAt, hj]]
theorem hjbLin_polyEval_eq {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ) (A :
  ((i : Fin d) → Fin (n i + 1)) → ℝ) : hjbLin (polyEval a b n A) = polyEval a b n (discreteLinOp a
  b n A) := by
  ext x; rw [hjbLin_eq_sum_univarDiffOp, discreteLinOp_apply]; change _ = polyEvalLinearMap a b n
    (∑ i : Fin d, discreteLinModeOp a b n i A) x; rw [map_sum, Finset.sum_apply]; exact
    Finset.sum_congr rfl fun i _ ↦ univarDiffOp_polyEval_update_eq hab n i A x
theorem hjbLin_mem_polySpace {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (n : Fin d → ℕ) {v :
  (Fin d → ℝ) → ℝ} (hv : v ∈ polySpace a b n) : hjbLin v ∈ polySpace a b n := by
  obtain ⟨A, rfl⟩ := hv; exact ⟨discreteLinOp a b n A, (hjbLin_polyEval_eq hab n A).symm⟩
/-- Discrete Laplace-like Tensor Train sum of bond rank `scaleBondRank 2 r`. -/
def discreteLaplaceSumTT {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (hr0 : r 0 = 1) (hrd : r
  (Fin.last d) = 1) (T : TTDecomposition d m r ℝ) (G : (i : Fin d) → Fin (m i) → CoreM(r, i)) :
  TTDecomposition d m sRank(r) ℝ where
  cores i α s β := laplaceBlockCore hr0 hrd i (T.slice i s) (G i s) α β
private lemma ttSuf_eq {d : ℕ} {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (T : TTDecomposition d m r ℝ)
  (idx : (i : Fin d) → Fin (m i)) (k : ℕ) (hk : k ≤ d) : T.suffixMat k hk idx = (toFTTRep T
  idx).suffixMat k hk 0 := by
  generalize hp : d - k = p; induction p generalizing k with
  | zero => obtain rfl : k = d := (by omega); simp
  | succ _ ih => have hlt : k < d := (by omega); rw [T.suffixMat_eq_slice_mul k hlt idx,
      (toFTTRep T idx).suffixMat_of_lt k hlt 0, ih (k + 1) hlt (by omega)]; rfl
theorem discreteLaplaceSumTT_eval {d : ℕ} (hd : 0 < d) {m : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (hr0
  : r 0 = 1) (hrd : r (Fin.last d) = 1) (T : TTDecomposition d m r ℝ) (G : (i : Fin d) → Fin (m i)
  → CoreM(r, i)) (idx : (i : Fin d) → Fin (m i)) : (discreteLaplaceSumTT hr0 hrd T G).prefixMat d
  le_rfl idx zFin(scaleBondRank_zero 2 r) zFin(scaleBondRank_last 2 r) = ∑ i : Fin d, (T.prefixMat
  i.1 i.2.le idx * G i (idx i) * T.suffixMat (i.1 + 1) i.2 idx) zFin(hr0) zFin(hrd) := by
  have hL : toFTTRep (discreteLaplaceSumTT hr0 hrd T G) idx =
      laplaceSumFTTRep hr0 hrd (toFTTRep T idx) (fun i _ ↦ G i (idx i)) :=
    congr_arg FTTRep.mk <| funext fun i ↦ funext fun _ ↦ Matrix.ext fun α β ↦ by
      rw [TTDecomposition.slice_apply]; rfl
  rw [ttPref_eq, hL, laplaceSumFTTRep_prefixMat_last hd hr0 hrd]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [ttPref_eq, ttSuf_eq]
theorem admitsTTWithRanks_sum_modeModified {d : ℕ} (hd : 0 < d) {m : Fin d → ℕ} {r : Fin (d + 1) →
  ℕ} (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1) [NeZero (r 0)] [NeZero (r (Fin.last d))] (T :
  TTDecomposition d m r ℝ) (T_mod : (i : Fin d) → TTDecomposition d m r ℝ) (hmod : ∀ (i j : Fin
  d), j ≠ i → ∀ s, (T_mod i).slice j s = T.slice j s) : AdmitsTTWithRanks sRank(r) (∑ i : Fin d,
  (T_mod i).eval) := by
  refine (admitsTTWithRanks_def _ _).mpr ⟨scaleBondRank_zero 2 r, scaleBondRank_last 2 r,
    discreteLaplaceSumTT hr0 hrd T (fun i s ↦ (T_mod i).slice i s), fun idx ↦ ?_⟩;
    rw [discreteLaplaceSumTT_eval hd hr0 hrd T (fun i s ↦ (T_mod i).slice i s) idx,
    Finset.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpref (k) (hki : k ≤ i.1) : (T_mod i).prefixMat k (hki.trans i.2.le) idx =
      T.prefixMat k (hki.trans i.2.le) idx := by
    induction k with
    | zero => rw [TTDecomposition.prefixMat_zero, TTDecomposition.prefixMat_zero]
    | succ k ih => rw [TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
        ih (Nat.le_of_succ_le hki), hmod i ⟨k, lt_of_lt_of_le hki i.2.le⟩ (Fin.ne_of_lt hki)]
  have hsuf (k) (hk : k ≤ d) : i.1 < k → (T_mod i).suffixMat k hk idx = T.suffixMat k hk idx := by
    generalize hp : d - k = p; induction p generalizing k with
    | zero => intro _; obtain rfl : k = d := (by omega); simp
    | succ _ ih => intro hik; have hlt : k < d := (by omega)
                   rw [(T_mod i).suffixMat_eq_slice_mul k hlt idx,
                     T.suffixMat_eq_slice_mul k hlt idx, hmod i ⟨k, hlt⟩ (Fin.ne_of_gt hik),
                     ih (k + 1) hlt (by omega) (Nat.lt_succ_of_lt hik)]
  rw [TTDecomposition.eval_def, ← (T_mod i).prefixMat_mul_slice_mul_suffixMat i idx, hpref i.1
    le_rfl, hsuf (i.1 + 1) i.2 (Nat.lt_succ_self i.1)]
theorem admitsTTWithRanks_discreteLinOp {d : ℕ} (hd : 0 < d) (a b : Fin d → ℝ) (n : Fin d → ℕ) {r
  : Fin (d + 1) → ℕ} {A : ((i : Fin d) → Fin (n i + 1)) → ℝ} (hA : AdmitsTTWithRanks r A) :
  AdmitsTTWithRanks sRank(r) (discreteLinOp a b n A) := by
  obtain ⟨hr0, hrd, T, hT⟩ := (admitsTTWithRanks_def r A).mp hA; have : NeZero (r 0) := ⟨by omega⟩
  have : NeZero (r (Fin.last d)) := ⟨by omega⟩; let T_mod : (i : Fin d) → TTDecomposition d
    (fun j ↦ n j + 1) r ℝ := fun i ↦ T.mapCore i (legM(a i, b i, n i))
  have hTe : T.eval = A := funext fun idx ↦ (TTDecomposition.eval_def T idx).trans (hT idx)
  rw [show discreteLinOp a b n A = ∑ i : Fin d, (T_mod i).eval by
    rw [discreteLinOp_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [discreteLinModeOp_apply, ← hTe, ← T.eval_mapCore i _]]
  exact admitsTTWithRanks_sum_modeModified hd hr0 hrd T T_mod fun i j hj s ↦
    T.slice_mapCore_ne hj _ s
end Papers.arxiv_2402_15285
