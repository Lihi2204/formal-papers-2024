module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fumio Hiroshima, Noriaki Teranishi,
   "Conjugate Operators of 1D-harmonic Oscillator", arXiv:2404.12286 (v3),
   https://arxiv.org/abs/2404.12286. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12286.Foundations

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Generalized Angle Operators: Core Operators and Super-Coherent Vectors

Core definitions and Lemmas 4.10–4.12 of Section 4.3 of Fumio Hiroshima and Noriaki Teranishi,
*Conjugate Operators of 1D-harmonic Oscillator* (`arXiv:2404.12286v3`):
generalized lowering/raising operators `g_{N+2} L²` and `f_N (L*)²`, recurrence `\label{fg}`,
commutator Lemma 4.10 (`\label{crfg}`), generalized super-coherent vectors `ξ_{α, f}`,
and domain/eigenvector Lemmas 4.11 (`\label{radc}`) and 4.12 (`\label{ev_gL0}`).

## Main declarations

- `gL2Op`, `fR2Op`, `ell2EvenFin`, `SatisfiesAngleComm`, `ell2EvenFin_le_fR2Op_pow_domain`,
  `satisfiesAngleComm_iff_eq_on_ell2EvenFin`, `satisfiesAngleComm_mul_eq`, `lemma_4_9_pow`,
  `lemma_4_9_comm`: Section 4.3 operators, recurrence `\label{fg}`, and Lemma 4.10 (`\label{crfg}`).
- `lemma_4_10_exp_mem`, `genSuperCoherent`, `genSuperCoherent_apply_even`,
  `genSuperCoherent_apply_odd`, `genSuperCoherent_mem_fR2Op_pow_domain`, `lemma_4_10_domain`,
  `lemma_4_11_domain`, `lemma_4_11_eigenvec`: generalized super-coherent vectors `ξ_{α, f}` and
  Lemmas 4.11 (`\label{radc}`) and 4.12 (`\label{ev_gL0}`).

## Source correspondence

Corresponds to `CAOT2.tex` (`arXiv:2404.12286v3`),
Section 4.3 (lines 1056–1182).
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2404_12286

/-! ### 0. Shared Operator and Series Helpers -/

theorem mapsTo_span_of_gens {A : ell2 →ₗ.[ℂ] ell2} {G : Set ell2} {S : Submodule ℂ ell2}
    (hG : ∀ g ∈ G, ∃ h : g ∈ A.domain, A ⟨g, h⟩ ∈ S) :
    ∀ v ∈ Submodule.span ℂ G, ∃ h : v ∈ A.domain, A ⟨v, h⟩ ∈ S := fun _ hv ↦
  Submodule.span_induction hG
    ⟨A.domain.zero_mem, by change A 0 ∈ S; rw [A.map_zero]; exact S.zero_mem⟩
    (fun x y _ _ ⟨hx, hAx⟩ ⟨hy, hAy⟩ ↦ ⟨A.domain.add_mem hx hy, by
      change A (⟨x, hx⟩ + ⟨y, hy⟩) ∈ S; rw [A.map_add]; exact S.add_mem hAx hAy⟩)
    (fun c x _ ⟨hx, hAx⟩ ↦ ⟨A.domain.smul_mem c hx, by
      change A (c • ⟨x, hx⟩) ∈ S; rw [A.map_smul]; exact S.smul_mem c hAx⟩) hv

theorem linearPMap_eq_on_span {A B : ell2 →ₗ.[ℂ] ell2} {G : Set ell2}
    (hG : ∀ g ∈ G, ∃ (hA : g ∈ A.domain) (hB : g ∈ B.domain), A ⟨g, hA⟩ = B ⟨g, hB⟩) :
    ∃ (hA : Submodule.span ℂ G ≤ A.domain) (hB : Submodule.span ℂ G ≤ B.domain),
      ∀ v : Submodule.span ℂ G, A ⟨v.1, hA v.2⟩ = B ⟨v.1, hB v.2⟩ := by
  have hA : Submodule.span ℂ G ≤ A.domain := Submodule.span_le.mpr fun g hg ↦ (hG g hg).1
  have hB : Submodule.span ℂ G ≤ B.domain := Submodule.span_le.mpr fun g hg ↦ (hG g hg).2.1
  refine ⟨hA, hB, fun ⟨v, hv⟩ ↦ Submodule.span_induction (fun g hg ↦ (hG g hg).2.2)
    (by change A 0 = B 0; simp)
    (fun x y hx hy ihx ihy ↦ by
      change A (⟨x, hA hx⟩ + ⟨y, hA hy⟩) = B (⟨x, hB hx⟩ + ⟨y, hB hy⟩)
      rw [A.map_add, B.map_add, ihx, ihy])
    (fun c x hx ihx ↦ by
      change A (c • ⟨x, hA hx⟩) = B (c • ⟨x, hB hx⟩)
      rw [A.map_smul, B.map_smul, ihx]) hv⟩

private lemma pow_succ_right_mem {A : ell2 →ₗ.[ℂ] ell2} {r : ℕ} {x : ell2}
    (h1 : x ∈ (A.pow r).domain) (h2 : A.pow r ⟨x, h1⟩ ∈ A.domain) :
    ∃ h3 : x ∈ (A.pow (r + 1)).domain, A.pow (r + 1) ⟨x, h3⟩ = A ⟨A.pow r ⟨x, h1⟩, h2⟩ := by
  induction r generalizing x with
  | zero =>
    exact ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_one]; exact h2,
      by rw [LinearPMap.pow_succ_apply, LinearPMap.pow_zero_apply]; rfl⟩
  | succ r ih =>
    have hx1 : x ∈ A.domain := LinearPMap.domainPow_succ_le_domain A r h1
    have hstep := LinearPMap.pow_succ_apply A r ⟨x, h1⟩
    obtain ⟨hn, hneq⟩ := ih (LinearPMap.apply_mem_domainPow h1) (hstep ▸ h2)
    exact ⟨by rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]; exact ⟨hx1, hn⟩,
      by rw [LinearPMap.pow_succ_apply, hneq]; exact congrArg A (Subtype.ext hstep.symm)⟩

private lemma smul_pow_of_mem {A : ell2 →ₗ.[ℂ] ell2} {α : ℂ} {m : ℕ} {x : ell2}
    (h : x ∈ (A.pow m).domain) :
    ∃ h1 : x ∈ ((α • A).pow m).domain, (α • A).pow m ⟨x, h1⟩ = α ^ m • A.pow m ⟨x, h⟩ := by
  induction m generalizing x with
  | zero =>
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
    rw [LinearPMap.pow_zero_apply, LinearPMap.pow_zero_apply, pow_zero, one_smul]
  | succ m ih =>
    have hx : x ∈ A.domain := LinearPMap.domainPow_succ_le_domain A m h
    have hAx : A ⟨x, hx⟩ ∈ (A.pow m).domain := LinearPMap.apply_mem_domainPow h
    obtain ⟨hsm, hsmeq⟩ := ih ((A.domainPow m).smul_mem α hAx)
    have h1 : x ∈ (α • A).domainPow (m + 1) := by
      rw [LinearPMap.mem_domainPow_succ]; exact ⟨hx, hsm⟩
    refine ⟨h1, ?_⟩
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply]
    have hst : (⟨(α • A) ⟨x, hx⟩, LinearPMap.apply_mem_domainPow h1⟩ : ((α • A).pow m).domain) =
        ⟨α • A ⟨x, hx⟩, hsm⟩ := rfl
    have harg : (⟨α • A ⟨x, hx⟩, (A.domainPow m).smul_mem α hAx⟩ : (A.pow m).domain) =
        α • ⟨A ⟨x, hx⟩, hAx⟩ := rfl
    rw [hst, hsmeq, harg, (A.pow m).map_smul, smul_smul, pow_succ]

private lemma mkEll2_even_summable {c : ℕ → ℂ} (hc : Summable fun k : ℕ ↦ ‖c k‖ ^ 2) :
    Summable fun n : ℕ ↦ ‖if 2 ∣ n then c (n / 2) else 0‖ ^ 2 := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp at h; omega
  refine (hinj.summable_iff fun n hn ↦ ?_).mp (hc.congr fun k ↦ by simp)
  have hnd : ¬ 2 ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
  simp [hnd]

private lemma tendsto_sum_xi_even (c : ℕ → ℂ) (hc : Summable fun k : ℕ ↦ ‖c k‖ ^ 2) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, c k • xi (2 * k)) atTop
      (𝓝 (mkEll2 (fun n ↦ if 2 ∣ n then c (n / 2) else 0) (mkEll2_even_summable hc))) := by
  set v : ell2 := mkEll2 (fun n ↦ if 2 ∣ n then c (n / 2) else 0) (mkEll2_even_summable hc)
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp at h; omega
  have hsub : HasSum (fun k : ℕ ↦ c k • xi (2 * k)) v := by
    refine ((hinj.hasSum_iff fun n hn ↦ ?_).mpr
      (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) v)).congr_fun fun k ↦ ?_
    · have hnd : ¬ 2 ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
      simp [v, mkEll2_apply, hnd]
    · ext j; simp [v, mkEll2_apply, xi_apply, lp.single_apply, Pi.single_apply]
  exact hsub.tendsto_sum_nat

theorem tendsto_finset_sum_ell2 {ι : Type*} (s : Finset ι) (u : ι → ℕ → ell2) (L : ι → ell2)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (L i))) :
    Tendsto (fun K : ℕ ↦ ∑ i ∈ s, u i K) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-! ### 1. Section 4.3 Operators and Lemma 4.10 (`\label{crfg}`) -/

/-- The generalized lowering operator `g_{N+2} L²` on `ℓ²(ℕ)`. -/
@[expose]
def gL2Op (g : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 :=
  opComp (diagOp (fun n ↦ g (n + 2))) ((leftShift ^ 2).toLinearMap.toPMap ⊤)

/-- The generalized raising operator `f_N (L*)²` on `ℓ²(ℕ)`. -/
@[expose]
def fR2Op (f : ℕ → ℂ) : ell2 →ₗ.[ℂ] ell2 :=
  opComp (diagOp f) ((rightShift ^ 2).toLinearMap.toPMap ⊤)

/-- The even finite-particle subspace `P_0 ℓ²_fin`. -/
@[expose]
def ell2EvenFin : Submodule ℂ ell2 :=
  ell2Fin.map projEven.toLinearMap

/-- Recurrence condition `g_{2k+2} f_{2k+2} - g_{2k} f_{2k} 1_{k ≥ 1} = β` (eq. `\label{fg}`). -/
@[expose]
def SatisfiesAngleComm (f g : ℕ → ℂ) (β : ℂ) : Prop :=
  ∀ k : ℕ, g (2 * k + 2) * f (2 * k + 2) - (if 1 ≤ k then g (2 * k) * f (2 * k) else 0) = β

/-- The even partial product `∏_{j=0}^{k-1} f(2(j + 1))`. -/
@[expose]
def fProd (f : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, f (2 * (j + 1))

theorem fProd_def (f : ℕ → ℂ) (k : ℕ) :
    fProd f k = ∏ j ∈ Finset.range k, f (2 * (j + 1)) := rfl

theorem mem_gL2Op_domain_iff {g : ℕ → ℂ} {φ : ell2} :
    φ ∈ (gL2Op g).domain ↔ Summable fun n : ℕ ↦ ‖g (n + 2)‖ ^ 2 * ‖φ (n + 2)‖ ^ 2 := by
  rw [gL2Op, opComp_domain, mem_opCompDomain_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨Submodule.mem_top, ?_⟩⟩
  · rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at h
    exact h.congr fun n ↦ by
      change ‖g (n + 2)‖ ^ 2 * ‖(leftShift ^ 2) φ n‖ ^ 2 = _; rw [leftShift_pow_apply]
  · rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
    exact h.congr fun n ↦ by
      change _ = ‖g (n + 2)‖ ^ 2 * ‖(leftShift ^ 2) φ n‖ ^ 2; rw [leftShift_pow_apply]

theorem gL2Op_apply {g : ℕ → ℂ} (φ : (gL2Op g).domain) (n : ℕ) :
    gL2Op g φ n = g (n + 2) * φ.1 (n + 2) := by
  change g (n + 2) * (leftShift ^ 2) φ.1 n = _; rw [leftShift_pow_apply]

private lemma mem_fR2Op_domain_iff {f : ℕ → ℂ} {φ : ell2} :
    φ ∈ (fR2Op f).domain ↔ Summable fun n : ℕ ↦ ‖f (n + 2)‖ ^ 2 * ‖φ n‖ ^ 2 := by
  rw [fR2Op, opComp_domain, mem_opCompDomain_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨Submodule.mem_top, ?_⟩⟩
  · rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable,
      ← summable_nat_add_iff 2] at h
    exact h.congr fun n ↦ by
      change ‖f (n + 2)‖ ^ 2 * ‖(rightShift ^ 2) φ (n + 2)‖ ^ 2 = _; simp [rightShift_pow_apply]
  · rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable,
      ← summable_nat_add_iff 2]
    exact h.congr fun n ↦ by
      change _ = ‖f (n + 2)‖ ^ 2 * ‖(rightShift ^ 2) φ (n + 2)‖ ^ 2; simp [rightShift_pow_apply]

private lemma fR2Op_apply {f : ℕ → ℂ} (φ : (fR2Op f).domain) (n : ℕ) :
    fR2Op f φ n = if 2 ≤ n then f n * φ.1 (n - 2) else 0 := by
  change f n * (rightShift ^ 2) φ.1 n = _; rw [rightShift_pow_apply]; split_ifs <;> ring

private lemma ell2EvenFin_eq_span :
    ell2EvenFin = Submodule.span ℂ (Set.range fun k : ℕ ↦ xi (2 * k)) := by
  change (Submodule.span ℂ (Set.range xi)).map projEven.toLinearMap = _
  rw [Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have heq : projEven (xi (k + k)) = xi (2 * k) := by
        ext j; simp only [projEven_apply, xi_apply]
        split_ifs with h1 h2 h2 <;> first | rfl | omega | exact (h1 ⟨k, by omega⟩).elim
      change projEven (xi (k + k)) ∈ _; rw [heq]; exact Submodule.subset_span ⟨k, rfl⟩
    · have h0 : projEven (xi (2 * k + 1)) = 0 := by
        ext j; simp only [projEven_apply, xi_apply, lp.coeFn_zero, Pi.zero_apply]
        split_ifs with h1 h2 <;> try rfl
        subst h2; exact (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩ h1).elim
      change projEven (xi (2 * k + 1)) ∈ _; rw [h0]; exact Submodule.zero_mem _
  · rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨xi (2 * k), ⟨2 * k, rfl⟩, ?_⟩
    ext j; simp only [ContinuousLinearMap.coe_coe, projEven_apply, xi_apply]
    split_ifs with h1 h2 h2 <;> first | rfl | (subst h2; exact (h1 ⟨k, by omega⟩).elim)

private lemma xi_mem_gL2Op_domain (g : ℕ → ℂ) (n : ℕ) : xi n ∈ (gL2Op g).domain :=
  mem_gL2Op_domain_iff.mpr <| summable_of_ne_finset_zero (s := {n - 2}) fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; simp [xi_apply, show k + 2 ≠ n by omega]

private lemma xi_mem_fR2Op_domain (f : ℕ → ℂ) (n : ℕ) : xi n ∈ (fR2Op f).domain :=
  mem_fR2Op_domain_iff.mpr <| summable_of_ne_finset_zero (s := {n}) fun k hk ↦ by
    simp only [Finset.mem_singleton] at hk; simp [xi_apply, hk]

private lemma fR2Op_xi (f : ℕ → ℂ) (n : ℕ) :
    fR2Op f ⟨xi n, xi_mem_fR2Op_domain f n⟩ = f (n + 2) • xi (n + 2) := by
  ext j; rw [fR2Op_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply, xi_apply]
  by_cases hj : j = n + 2
  · subst hj; simp
  · by_cases h2 : 2 ≤ j
    · simp [hj, h2, show j - 2 ≠ n by omega]
    · simp [hj, h2]

private lemma gL2Op_xi (g : ℕ → ℂ) (n : ℕ) :
    gL2Op g ⟨xi n, xi_mem_gL2Op_domain g n⟩ = if 2 ≤ n then g n • xi (n - 2) else 0 := by
  ext j; rw [gL2Op_apply, xi_apply]
  by_cases h2 : 2 ≤ n
  · simp only [h2, ↓reduceIte, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, xi_apply]
    by_cases hj : j + 2 = n
    · subst hj; simp
    · simp [hj, show j ≠ n - 2 by omega]
  · simp [h2, show j + 2 ≠ n by omega]

private lemma fR2Op_pow_xi (f : ℕ → ℂ) (n k : ℕ) :
    ∃ h : xi (2 * k) ∈ ((fR2Op f).pow n).domain,
      (fR2Op f).pow n ⟨xi (2 * k), h⟩ =
        (∏ j ∈ Finset.range n, f (2 * (k + j + 1))) • xi (2 * (k + n)) := by
  induction n generalizing k with
  | zero =>
    refine ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top, ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, one_smul, add_zero]; rfl
  | succ n ih =>
    obtain ⟨hn, hneq⟩ := ih (k + 1)
    have hmem : xi (2 * k) ∈ (fR2Op f).domainPow (n + 1) := by
      rw [LinearPMap.mem_domainPow_succ]
      exact ⟨xi_mem_fR2Op_domain f (2 * k), by
        rw [fR2Op_xi, show 2 * k + 2 = 2 * (k + 1) by omega]
        exact ((fR2Op f).domainPow n).smul_mem _ hn⟩
    refine ⟨hmem, ?_⟩
    rw [LinearPMap.pow_succ_apply]
    have hst : (⟨fR2Op f ⟨xi (2 * k), xi_mem_fR2Op_domain f (2 * k)⟩,
        LinearPMap.apply_mem_domainPow hmem⟩ : ((fR2Op f).pow n).domain) =
        f (2 * (k + 1)) • ⟨xi (2 * (k + 1)), hn⟩ :=
      Subtype.ext (by change fR2Op f ⟨xi (2 * k), _⟩ = _; rw [fR2Op_xi]; rfl)
    rw [hst, ((fR2Op f).pow n).map_smul, hneq, smul_smul, show k + 1 + n = k + (n + 1) by omega]
    congr 1; rw [Finset.prod_range_succ']; simp only [add_zero, mul_comm (f (2 * (k + 1)))]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by congr 1; omega

/-- Every even finite-particle vector lies in `D((f_N (L*)²)^n)`. -/
theorem ell2EvenFin_le_fR2Op_pow_domain (f : ℕ → ℂ) (n : ℕ) :
    ell2EvenFin ≤ ((fR2Op f).pow n).domain := by
  rw [ell2EvenFin_eq_span, Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact (fR2Op_pow_xi f n k).1

/-- Equivalence of `SatisfiesAngleComm f g β` with eq. `\label{fg}` on `P_0 ℓ²_fin`. -/
theorem satisfiesAngleComm_iff_eq_on_ell2EvenFin (f g : ℕ → ℂ) (β : ℂ) :
    SatisfiesAngleComm f g β ↔
      ∀ φ : ell2EvenFin,
        ∃ (h1 : φ.1 ∈ (diagOp (fun n ↦ g (n + 2) * f (n + 2))).domain)
          (h2 : φ.1 ∈ (opComp (diagOp (fun n ↦ g n * f n))
            (projGe2.toLinearMap.toPMap ⊤)).domain),
          diagOp (fun n ↦ g (n + 2) * f (n + 2)) ⟨φ.1, h1⟩ -
            opComp (diagOp (fun n ↦ g n * f n)) (projGe2.toLinearMap.toPMap ⊤) ⟨φ.1, h2⟩ =
            β • φ.1 := by
  have hdom : ∀ (w : ℕ → ℂ) (φ : ell2EvenFin), φ.1 ∈ (diagOp w).domain := fun w φ ↦
    (ell2EvenFin_eq_span ▸ Submodule.span_le.mpr
      (by rintro _ ⟨k, rfl⟩; exact MeasureTheory.lpDiagonalOp_single_mem w (2 * k) 1)) φ.2
  constructor
  · intro hfg ⟨φ, hφ⟩
    have h2 : φ ∈ (opComp (diagOp (fun n ↦ g n * f n))
        (projGe2.toLinearMap.toPMap ⊤)).domain := mem_opCompDomain_iff.mpr ⟨Submodule.mem_top, by
      have h0 := hdom (fun n ↦ g n * f n) ⟨φ, hφ⟩
      rw [MeasureTheory.lpDiagonalOp_domain,
        MeasureTheory.mem_lpDiagonalOpDomain_iff_summable] at h0 ⊢
      exact h0.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        change ‖g n * f n‖ ^ 2 * ‖projGe2 φ n‖ ^ 2 ≤ _
        rw [projGe2_apply]; split_ifs
        · exact le_rfl
        · simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; positivity⟩
    refine ⟨hdom _ ⟨φ, hφ⟩, h2, ?_⟩
    ext j
    change (g (j + 2) * f (j + 2)) * φ j - (g j * f j) * projGe2 φ j = β * φ j
    rw [projGe2_apply]
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      have hspec := hfg k
      by_cases h1k : 1 ≤ k
      · simp only [h1k, show 2 ≤ 2 * k by omega, ↓reduceIte] at hspec ⊢
        linear_combination hspec * φ (2 * k)
      · simp only [h1k, show ¬ 2 ≤ 2 * k by omega, ↓reduceIte, sub_zero] at hspec ⊢
        linear_combination hspec * φ (2 * k)
    · obtain ⟨ψ, _, rfl⟩ := Submodule.mem_map.mp hφ
      have h0 : projEven ψ (2 * k + 1) = 0 := by
        simp [projEven_apply, Nat.not_even_iff_odd.mpr ⟨k, rfl⟩]
      change (g _ * f _) * projEven ψ (2 * k + 1) -
        (g _ * f _) * (if 2 ≤ 2 * k + 1 then projEven ψ (2 * k + 1) else 0) =
        β * projEven ψ (2 * k + 1)
      rw [h0]; split_ifs <;> ring
  · intro heq k
    obtain ⟨_, _, hval⟩ := heq ⟨xi (2 * k), ell2EvenFin_eq_span ▸ Submodule.subset_span ⟨k, rfl⟩⟩
    have hc := congrArg (fun v : ell2 ↦ v (2 * k)) hval
    change (g (2 * k + 2) * f (2 * k + 2)) * xi (2 * k) (2 * k) -
      (g (2 * k) * f (2 * k)) * projGe2 (xi (2 * k)) (2 * k) = β * xi (2 * k) (2 * k) at hc
    rw [projGe2_apply, xi_apply] at hc
    by_cases h1k : 1 ≤ k
    · simpa [h1k, show 2 ≤ 2 * k by omega] using hc
    · simpa [h1k, show ¬ 2 ≤ 2 * k by omega] using hc

/-- Consequence of eq. `\label{fg}`: `g(2k + 2) f(2k + 2) = (k + 1) β`. -/
theorem satisfiesAngleComm_mul_eq {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β) :
    ∀ k : ℕ, g (2 * k + 2) * f (2 * k + 2) = ((k + 1 : ℕ) : ℂ) * β := fun k ↦ by
  induction k with
  | zero => simpa using hfg 0
  | succ k ih =>
    have hs := hfg (k + 1)
    simp only [Nat.succ_le_succ (Nat.zero_le k), ↓reduceIte, show 2 * (k + 1) = 2 * k + 2 by omega,
      ih] at hs
    push_cast at hs ⊢; linear_combination hs

/-- **Lemma 4.10 (`\label{crfg}`, iterated commutator)**:
Under `\label{fg}`, `[g_{N+2} L², (f_N (L*)²)^n] = n β (f_N (L*)²)^{n - 1}` on `P_0 ℓ²_fin`. -/
theorem lemma_4_9_pow {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β) (n : ℕ)
    (φ : ell2EvenFin) :
    ∃ h : φ.1 ∈ (opComm (gL2Op g) ((fR2Op f).pow n)).domain,
      opComm (gL2Op g) ((fR2Op f).pow n) ⟨φ.1, h⟩ =
        ((n : ℂ) * β) • (fR2Op f).pow (n - 1)
          ⟨φ.1, ell2EvenFin_le_fR2Op_pow_domain f (n - 1) φ.2⟩ := by
  obtain ⟨hA, _, hEq⟩ := linearPMap_eq_on_span
    (A := opComm (gL2Op g) ((fR2Op f).pow n)) (B := ((n : ℂ) * β) • (fR2Op f).pow (n - 1))
    (G := Set.range fun k : ℕ ↦ xi (2 * k)) (by
      rintro _ ⟨k, rfl⟩
      obtain ⟨hFn, hFn_eq⟩ := fR2Op_pow_xi f n k
      obtain ⟨hFn1, hFn1_eq⟩ := fR2Op_pow_xi f (n - 1) k
      have hGF : (fR2Op f).pow n ⟨xi (2 * k), hFn⟩ ∈ (gL2Op g).domain :=
        hFn_eq ▸ (gL2Op g).domain.smul_mem _ (xi_mem_gL2Op_domain g _)
      have hG := xi_mem_gL2Op_domain g (2 * k)
      have hFG : gL2Op g ⟨xi (2 * k), hG⟩ ∈ ((fR2Op f).pow n).domain := by
        rw [gL2Op_xi]; split_ifs with hk
        · rw [show 2 * k - 2 = 2 * (k - 1) by omega]
          exact ((fR2Op f).pow n).domain.smul_mem _ (fR2Op_pow_xi f n (k - 1)).1
        · exact ((fR2Op f).pow n).domain.zero_mem
      refine ⟨mem_opComm_domain_iff.mpr ⟨⟨hFn, hGF⟩, ⟨hG, hFG⟩⟩, hFn1, ?_⟩
      rw [opComm_apply hFn hGF hG hFG]
      change gL2Op g ⟨_, hGF⟩ - (fR2Op f).pow n ⟨_, hFG⟩ =
        ((n : ℂ) * β) • (fR2Op f).pow (n - 1) ⟨xi (2 * k), hFn1⟩
      have ha : (⟨(fR2Op f).pow n ⟨xi (2 * k), hFn⟩, hGF⟩ : (gL2Op g).domain) =
          (∏ j ∈ Finset.range n, f (2 * (k + j + 1))) •
            ⟨xi (2 * (k + n)), xi_mem_gL2Op_domain g _⟩ := Subtype.ext hFn_eq
      rw [ha, (gL2Op g).map_smul, gL2Op_xi, hFn1_eq, smul_smul]
      cases n with
      | zero => rw [LinearPMap.pow_zero_apply]; simp [gL2Op_xi]
      | succ m =>
        rw [show (if 2 ≤ 2 * (k + (m + 1)) then g (2 * (k + (m + 1))) •
            xi (2 * (k + (m + 1)) - 2) else 0) = g (2 * (k + (m + 1))) • xi (2 * (k + m)) by
          simp [show 2 ≤ 2 * (k + (m + 1)) by omega, show 2 * (k + (m + 1)) - 2 = 2 * (k + m) by
            omega], smul_smul, Nat.add_sub_cancel]
        have hp1 : (∏ j ∈ Finset.range (m + 1), f (2 * (k + j + 1))) * g (2 * (k + (m + 1))) =
            (((k + m + 1 : ℕ) : ℂ) * β) * ∏ j ∈ Finset.range m, f (2 * (k + j + 1)) := by
          rw [Finset.prod_range_succ, mul_assoc, mul_comm (f _),
            show 2 * (k + m + 1) = 2 * (k + m) + 2 by omega,
            show 2 * (k + (m + 1)) = 2 * (k + m) + 2 by omega,
            satisfiesAngleComm_mul_eq hfg (k + m)]; ring
        rw [hp1]
        by_cases hk1 : 1 ≤ k
        · obtain ⟨hFp, hFp_eq⟩ := fR2Op_pow_xi f (m + 1) (k - 1)
          have hb : (⟨gL2Op g ⟨xi (2 * k), hG⟩, hFG⟩ : ((fR2Op f).pow (m + 1)).domain) =
              g (2 * k) • ⟨xi (2 * (k - 1)), hFp⟩ := Subtype.ext (by
            change gL2Op g ⟨xi (2 * k), hG⟩ = g (2 * k) • xi (2 * (k - 1))
            rw [gL2Op_xi]; simp [show 2 ≤ 2 * k by omega, show 2 * k - 2 = 2 * (k - 1) by omega])
          rw [hb, ((fR2Op f).pow (m + 1)).map_smul, hFp_eq, smul_smul,
            show k - 1 + (m + 1) = k + m by omega]
          have hp2 : g (2 * k) * ∏ j ∈ Finset.range (m + 1), f (2 * (k - 1 + j + 1)) =
              ((k : ℂ) * β) * ∏ j ∈ Finset.range m, f (2 * (k + j + 1)) := by
            rw [Finset.prod_range_succ', mul_comm (∏ _ ∈ _, _), ← mul_assoc,
              show 2 * (k - 1 + 0 + 1) = 2 * (k - 1) + 2 by omega,
              show 2 * k = 2 * (k - 1) + 2 by omega, satisfiesAngleComm_mul_eq hfg (k - 1),
              show k - 1 + 1 = k by omega]
            congr 1; exact Finset.prod_congr rfl fun j _ ↦ by congr 1; omega
          rw [hp2, ← sub_smul]; congr 1; push_cast; ring
        · obtain rfl : k = 0 := by omega
          have hb : (⟨gL2Op g ⟨xi 0, hG⟩, hFG⟩ : ((fR2Op f).pow (m + 1)).domain) = 0 :=
            Subtype.ext (by change gL2Op g ⟨xi 0, hG⟩ = 0; rw [gL2Op_xi]; simp)
          rw [hb, ((fR2Op f).pow (m + 1)).map_zero, sub_zero]; congr 1; push_cast; ring)
  exact ⟨hA (ell2EvenFin_eq_span ▸ φ.2), hEq ⟨φ.1, ell2EvenFin_eq_span ▸ φ.2⟩⟩

/-- **Lemma 4.10 (`\label{crfg}`, base commutator)**:
Under `\label{fg}`, `[g_{N+2} L², f_N (L*)²] = β 1` on `P_0 ℓ²_fin`. -/
theorem lemma_4_9_comm {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β)
    (φ : ell2EvenFin) :
    ∃ h : φ.1 ∈ (opComm (gL2Op g) (fR2Op f)).domain,
      opComm (gL2Op g) (fR2Op f) ⟨φ.1, h⟩ = β • φ.1 := by
  have h1 := lemma_4_9_pow hfg 1 φ
  rw [LinearPMap.pow_one] at h1
  obtain ⟨h, heq⟩ := h1
  exact ⟨h, by rw [heq]; simp only [Nat.cast_one, one_mul]; rfl⟩

/-! ### 2. Lemmas 4.10 and 4.11 (`\label{radc}`, `\label{ev_gL0}`) -/

private lemma exists_geom_bound_fProd {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ENNReal.ofReal ρ < Mf) (M : ℕ) :
    ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
      ∀ k : ℕ, ρ ^ k / (k.factorial : ℝ) * ‖fProd f (k + M)‖ ≤ C * q ^ k := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hρ
  have hs_ne : s ≠ ⊤ := ne_top_of_lt hs2
  let r : ℝ := s.toReal
  have hr_eq : ENNReal.ofReal r = s := ENNReal.ofReal_toReal hs_ne
  have hr_pos : 0 < r := ENNReal.toReal_pos (bot_le.trans_lt hs1).ne' hs_ne
  have hρdiv : ρ / r < 1 := (div_lt_one hr_pos).mpr
    ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp (hr_eq.symm ▸ hs1))
  let q : ℝ := (ρ / r + 1) / 2
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hρq : ρ / r < q := by dsimp only [q]; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    ((tendsto_order.mp hMf).1 (ENNReal.ofReal r) (hr_eq.symm ▸ hs2)).mono fun n hn ↦ by
      by_contra hle; exact (not_le_of_gt hn) (ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
  have hstep : ∃ K : ℕ, ∀ k ≥ K, ρ * (‖f (2 * (k + M + 1))‖ / ((k + 1 : ℕ) : ℝ)) ≤ q := by
    by_cases hρz : ρ = 0
    · exact ⟨0, fun k _ ↦ by simp [hρz, hq0.le]⟩
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρz)
      have hsub_pos : 0 < q * r / ρ - 1 := by
        have := (div_lt_iff₀ hr_pos).mp hρq
        have : 1 < q * r / ρ := (lt_div_iff₀ hρpos).mpr (by linarith); linarith
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((M : ℝ) / (q * r / ρ - 1))
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have hfr : r * ‖f (2 * (k + M + 1))‖ < ((k + M + 1 : ℕ) : ℝ) :=
        (lt_div_iff₀ (norm_pos_iff.mpr (hf0 (k + M + 1) (by omega)))).mp
          (hN₁ (k + M + 1) (by omega))
      have hdiv_le : ‖f (2 * (k + M + 1))‖ / ((k + M + 1 : ℕ) : ℝ) ≤ r⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hr_pos]; linarith
      have hk2 : (M : ℝ) < ((k : ℝ) + 1) * (q * r / ρ - 1) := by
        simpa using (div_lt_iff₀ hsub_pos).mp (lt_of_lt_of_le hN₂
          (by exact_mod_cast show N₂ ≤ k + 1 by omega))
      have hshift_le : ((k + M + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ q * r / ρ := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith
      calc ρ * (‖f (2 * (k + M + 1))‖ / ((k + 1 : ℕ) : ℝ))
          = ρ * (‖f (2 * (k + M + 1))‖ / ((k + M + 1 : ℕ) : ℝ)) *
              (((k + M + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
            field_simp [show ((k + M + 1 : ℕ) : ℝ) ≠ 0 by positivity,
              show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
        _ ≤ ρ * r⁻¹ * (q * r / ρ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le hρ0) hshift_le
              (by positivity) (by positivity)
        _ = q := by field_simp [hρpos.ne', hr_pos.ne']
  obtain ⟨K, hK⟩ := hstep
  let u : ℕ → ℝ := fun k ↦ ρ ^ k / (k.factorial : ℝ) * ‖fProd f (k + M)‖
  have hu0 : ∀ k, 0 ≤ u k := fun k ↦ by unfold u; positivity
  have hus : ∀ k, u (k + 1) = (ρ * (‖f (2 * (k + M + 1))‖ / ((k + 1 : ℕ) : ℝ))) * u k := fun k ↦ by
    simp only [u, fProd, show k + 1 + M = (k + M) + 1 by omega, Finset.prod_range_succ,
      norm_mul, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp [show (k.factorial : ℝ) ≠ 0 by positivity, show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have htail : ∀ j : ℕ, u (K + j) ≤ q ^ j * u K := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hus, pow_succ']
      calc _ ≤ q * u (K + j) := mul_le_mul_of_nonneg_right (hK (K + j) (by omega)) (hu0 _)
        _ ≤ q * (q ^ j * u K) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q * q ^ j * u K := by ring
  let C : ℝ := ∑ j ∈ Finset.range (K + 1), u j / q ^ j
  refine ⟨q, C, hq0, hq1,
    Finset.sum_nonneg fun j _ ↦ div_nonneg (hu0 j) (pow_nonneg hq0.le j), fun k ↦ ?_⟩
  have hleC : ∀ j ≤ K, u j ≤ C * q ^ j := fun j hj ↦
    (div_le_iff₀ (pow_pos hq0 j)).mp <| Finset.single_le_sum
      (fun i _ ↦ div_nonneg (hu0 i) (pow_nonneg hq0.le i)) (Finset.mem_range.mpr (by omega))
  by_cases hk : k ≤ K
  · exact hleC k hk
  · rw [show k = K + (k - K) by omega]
    calc u (K + (k - K)) ≤ q ^ (k - K) * u K := htail (k - K)
      _ ≤ q ^ (k - K) * (C * q ^ K) :=
          mul_le_mul_of_nonneg_left (hleC K le_rfl) (pow_nonneg hq0.le _)
      _ = C * q ^ (K + (k - K)) := by rw [pow_add]; ring

theorem summable_poly_fProd_sq {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) (D M : ℕ) :
    Summable fun k : ℕ ↦
      ((k + 1 : ℝ) ^ D) * (‖α‖ ^ k / (k.factorial : ℝ) * ‖fProd f (k + M)‖) ^ 2 := by
  obtain ⟨q, C, hq0, hq1, _, hbd⟩ := exists_geom_bound_fProd hf0 hMf (norm_nonneg α) hα M
  have hpoly := summable_pow_mul_geometric_of_norm_lt_one D
    (by rw [Real.norm_of_nonneg (sq_nonneg q)]; nlinarith : ‖q ^ 2‖ < 1)
  have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ D * (q ^ 2) ^ k :=
    (((summable_nat_add_iff 1).mpr hpoly).mul_right (q ^ 2)⁻¹).congr fun k ↦ by
      rw [pow_succ]; field_simp [show q ^ 2 ≠ 0 by positivity]
  refine (hshift.mul_left (C ^ 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hsq : (‖α‖ ^ k / (k.factorial : ℝ) * ‖fProd f (k + M)‖) ^ 2 ≤ C ^ 2 * (q ^ 2) ^ k := by
    calc _ ≤ (C * q ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) (hbd k) 2
      _ = C ^ 2 * (q ^ 2) ^ k := by rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  rw [show ((k : ℝ) + 1) ^ D = ((k + 1 : ℕ) : ℝ) ^ D by push_cast; rfl]
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) D]

private lemma tendsto_opExp_fR2Op_vacuum {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) :
    let c : ℕ → ℂ := fun k ↦ α ^ k / (k.factorial : ℂ) * fProd f k
    let hc : Summable fun k : ℕ ↦ ‖c k‖ ^ 2 :=
      (summable_poly_fProd_sq hf0 hMf hα 0 0).congr fun k ↦ by simp [c, norm_pow]
    ∃ hdom : ∀ k : ℕ, vacuum ∈ (((k.factorial : ℂ)⁻¹) • (α • fR2Op f).pow k).domain,
      Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
          (((k.factorial : ℂ)⁻¹) • (α • fR2Op f).pow k) ⟨vacuum, hdom k⟩) atTop
        (𝓝 (mkEll2 (fun n ↦ if 2 ∣ n then c (n / 2) else 0) (mkEll2_even_summable hc))) := by
  intro c hc
  have hdom : ∀ k : ℕ, vacuum ∈ (((k.factorial : ℂ)⁻¹) • (α • fR2Op f).pow k).domain :=
    fun k ↦ (smul_pow_of_mem (α := α) (diagRightShift_pow_vacuum_mem f 2 k)).1
  have hcongr : (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
      (((k.factorial : ℂ)⁻¹) • (α • fR2Op f).pow k) ⟨vacuum, hdom k⟩) =
      fun K : ℕ ↦ ∑ k ∈ Finset.range K, c k • xi (2 * k) := by
    funext K; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((k.factorial : ℂ)⁻¹) •
      (α • opComp (diagOp f) ((rightShift ^ 2).toLinearMap.toPMap ⊤)).pow k ⟨vacuum, hdom k⟩ = _
    rw [(smul_pow_of_mem (α := α) (diagRightShift_pow_vacuum_mem f 2 k)).2,
      diagRightShift_pow_vacuum_apply, smul_smul, smul_smul, mul_comm k 2]
    congr 1; simp only [c, fProd, div_eq_mul_inv]
    rw [show (∏ j ∈ Finset.range k, f ((j + 1) * 2)) = ∏ j ∈ Finset.range k, f (2 * (j + 1)) from
      Finset.prod_congr rfl fun j _ ↦ by rw [mul_comm]]; ring
  refine ⟨hdom, ?_⟩
  rw [hcongr]
  exact tendsto_sum_xi_even c hc

/-- **Lemma 4.11 (`\label{radc}`, Part 1)**: Under the convergence-radius hypothesis
`M_f = lim_{n → ∞} n / |f(2n)|` and `|α| < M_f`, `Ω ∈ D(e^{α f_N (L*)²})`. -/
theorem lemma_4_10_exp_mem {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) :
    vacuum ∈ (opExp (α • fR2Op f)).domain := by
  obtain ⟨hdom, ht⟩ := tendsto_opExp_fR2Op_vacuum hf0 hMf hα
  exact ⟨hdom, _, ht⟩

/-- The generalized super-coherent vector `ξ_{α, f} = e^{α f_N (L*)²} Ω` for `|α| < M_f`. -/
@[expose]
def genSuperCoherent (f : ℕ → ℂ) (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (α : ℂ) (hα : ENNReal.ofReal ‖α‖ < Mf) : ell2 :=
  opExp (α • fR2Op f) ⟨vacuum, lemma_4_10_exp_mem hf0 hMf hα⟩

@[simp]
theorem genSuperCoherent_apply_even {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (α : ℂ) (hα : ENNReal.ofReal ‖α‖ < Mf) (k : ℕ) :
    genSuperCoherent f hf0 hMf α hα (2 * k) =
      α ^ k / (k.factorial : ℂ) * ∏ j ∈ Finset.range k, f (2 * (j + 1)) := by
  obtain ⟨hdom, ht⟩ := tendsto_opExp_fR2Op_vacuum hf0 hMf hα
  rw [show genSuperCoherent f hf0 hMf α hα = _ from opSeries_apply_eq hdom ht]
  simp [mkEll2_apply, fProd]

@[simp]
theorem genSuperCoherent_apply_odd {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    (α : ℂ) (hα : ENNReal.ofReal ‖α‖ < Mf) (k : ℕ) :
    genSuperCoherent f hf0 hMf α hα (2 * k + 1) = 0 := by
  obtain ⟨hdom, ht⟩ := tendsto_opExp_fR2Op_vacuum hf0 hMf hα
  rw [show genSuperCoherent f hf0 hMf α hα = _ from opSeries_apply_eq hdom ht]
  simp [mkEll2_apply, show ¬ 2 ∣ 2 * k + 1 by omega]

private lemma mem_numberOp_pow_domain_iff (l : ℕ) (φ : ell2) :
    φ ∈ (numberOp.pow l).domain ↔ Summable fun n : ℕ ↦ ((n : ℝ) ^ l) ^ 2 * ‖φ n‖ ^ 2 := by
  induction l generalizing φ with
  | zero => rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; simp [ell2_summable_norm_sq]
  | succ l ih =>
    rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]
    refine ⟨fun ⟨_, h2⟩ ↦ ((ih _).mp h2).congr fun n ↦ by
      rw [numberOp_apply, norm_mul, Complex.norm_natCast, mul_pow, pow_succ]; ring, fun hs ↦ ?_⟩
    have h1 : φ ∈ numberOp.domain := mem_numberOp_domain_iff.mpr <|
      hs.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
        rcases n with _ | m
        · simp
        · have hpow : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ (l + 1) := by
            simpa using pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
              (by omega : 1 ≤ l + 1)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2) (sq_nonneg _)
    exact ⟨h1, (ih _).mpr <| hs.congr fun n ↦ by
      rw [numberOp_apply, norm_mul, Complex.norm_natCast, mul_pow, pow_succ]; ring⟩

/-- Domain membership and exact coordinates of `(f_N (L*)²)^m ξ_{α, f}`. -/
theorem genSuperCoherent_mem_fR2Op_pow_domain {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0)
    {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) (m : ℕ) :
    ∃ h : genSuperCoherent f hf0 hMf α hα ∈ ((fR2Op f).pow m).domain,
      (∀ k : ℕ, (fR2Op f).pow m ⟨genSuperCoherent f hf0 hMf α hα, h⟩ (2 * k + 1) = 0) ∧
      (∀ k : ℕ, (fR2Op f).pow m ⟨genSuperCoherent f hf0 hMf α hα, h⟩ (2 * k) =
        if m ≤ k then α ^ (k - m) / ((k - m).factorial : ℂ) * fProd f k else 0) := by
  induction m with
  | zero =>
    exact ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact Submodule.mem_top,
      fun k ↦ by rw [LinearPMap.pow_zero_apply]; exact genSuperCoherent_apply_odd hf0 hMf α hα k,
      fun k ↦ by rw [LinearPMap.pow_zero_apply]; simp [genSuperCoherent_apply_even, fProd]⟩
  | succ m ih =>
    obtain ⟨hm, hodd, heven⟩ := ih
    let v : ell2 := (fR2Op f).pow m ⟨genSuperCoherent f hf0 hMf α hα, hm⟩
    have hv_dom : v ∈ (fR2Op f).domain := by
      rw [mem_fR2Op_domain_iff]
      have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp at h; omega
      refine (hinj.summable_iff fun n hn ↦ ?_).mp ?_
      · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact (hn ⟨k, by dsimp; omega⟩).elim
        · change ‖f (2 * k + 1 + 2)‖ ^ 2 * ‖v (2 * k + 1)‖ ^ 2 = 0; rw [hodd k]; simp
      · rw [← summable_nat_add_iff m]
        refine (summable_poly_fProd_sq hf0 hMf hα 0 (m + 1)).congr fun j ↦ ?_
        simp only [Function.comp_apply, pow_zero, one_mul, v, heven (j + m),
          show m ≤ j + m by omega, ↓reduceIte, Nat.add_sub_cancel]
        have hf : ‖f (2 * (j + m) + 2)‖ * ‖fProd f (j + m)‖ = ‖fProd f (j + (m + 1))‖ := by
          rw [show j + (m + 1) = (j + m) + 1 by omega]
          unfold fProd; rw [Finset.prod_range_succ, norm_mul, mul_comm]; congr 2
        simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]; rw [← hf]; ring
    obtain ⟨hmem, happly⟩ := pow_succ_right_mem hm hv_dom
    refine ⟨hmem, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [happly, fR2Op_apply]; split_ifs with h2
      · rw [show 2 * k + 1 - 2 = 2 * (k - 1) + 1 by omega, hodd (k - 1), mul_zero]
      · rfl
    · rw [happly, fR2Op_apply]
      by_cases hk : m + 1 ≤ k
      · simp only [show 2 ≤ 2 * k by omega, hk, ↓reduceIte, show 2 * k - 2 = 2 * (k - 1) by omega,
          heven (k - 1), show m ≤ k - 1 by omega, show k - 1 - m = k - (m + 1) by omega]
        have hf : f (2 * k) * fProd f (k - 1) = fProd f k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega]; unfold fProd; rw [Finset.prod_range_succ]
          rw [mul_comm]; congr 2; omega
        calc _ = α ^ (k - (m + 1)) / ((k - (m + 1)).factorial : ℂ) *
              (f (2 * k) * fProd f (k - 1)) := by ring
          _ = _ := by rw [hf]
      · simp only [hk, ↓reduceIte]; split_ifs with h2
        · rw [show 2 * k - 2 = 2 * (k - 1) by omega]; change f (2 * k) * v (2 * (k - 1)) = 0
          rw [heven (k - 1)]; simp [show ¬ m ≤ k - 1 by omega]
        · rfl

/-- **Lemma 4.11 (`\label{radc}`, Part 2)**:
For all `l, m ∈ ℕ` and `|α| < M_f`, `ξ_{α, f} ∈ D(N^l (f_N (L*)²)^m)`. -/
theorem lemma_4_10_domain {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) (l m : ℕ) :
    genSuperCoherent f hf0 hMf α hα ∈ (opComp (numberOp.pow l) ((fR2Op f).pow m)).domain := by
  obtain ⟨hm, hodd, heven⟩ := genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα m
  refine mem_opCompDomain_iff.mpr ⟨hm, (mem_numberOp_pow_domain_iff l _).mpr ?_⟩
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp at h; omega
  refine (hinj.summable_iff fun n hn ↦ ?_).mp ?_
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact (hn ⟨k, by dsimp; omega⟩).elim
    · rw [hodd k]; simp
  · rw [← summable_nat_add_iff m]
    refine ((summable_poly_fProd_sq hf0 hMf hα (2 * l) m).mul_left
      ((2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * l))).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun j ↦ ?_
    simp only [Function.comp_apply, heven (j + m), show m ≤ j + m by omega, ↓reduceIte,
      Nat.add_sub_cancel, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hpoly : (((2 * (j + m) : ℕ) : ℝ) ^ l) ^ 2 ≤
        (2 * ((m + 1 : ℕ) : ℝ)) ^ (2 * l) * ((j : ℝ) + 1) ^ (2 * l) := by
      rw [← pow_mul, mul_comm l 2, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ (2 * l)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) m]
    nlinarith [sq_nonneg (‖α‖ ^ j / (j.factorial : ℝ) * ‖fProd f (j + m)‖)]

theorem gL2Op_fR2Op_pow_genSuperCoherent {f g : ℕ → ℂ} {β : ℂ}
    (hfg : SatisfiesAngleComm f g β) (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) (n : ℕ) :
    let Xn := (fR2Op f).pow n ⟨genSuperCoherent f hf0 hMf α hα,
      (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα n).1⟩
    let Xprev := (fR2Op f).pow (n - 1) ⟨genSuperCoherent f hf0 hMf α hα,
      (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα (n - 1)).1⟩
    ∃ hY : Xn ∈ (gL2Op g).domain, gL2Op g ⟨Xn, hY⟩ = (α * β) • Xn + ((n : ℂ) * β) • Xprev := by
  obtain ⟨hXn, hXn_odd, hXn_even⟩ := genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα n
  obtain ⟨hXp, hXp_odd, hXp_even⟩ := genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα (n - 1)
  set Xn := (fR2Op f).pow n ⟨genSuperCoherent f hf0 hMf α hα, hXn⟩
  set Xprev := (fR2Op f).pow (n - 1) ⟨genSuperCoherent f hf0 hMf α hα, hXp⟩
  set rhs : ell2 := (α * β) • Xn + ((n : ℂ) * β) • Xprev
  have hcoord : ∀ j : ℕ, g (j + 2) * Xn (j + 2) = rhs j := fun j ↦ by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega]
      change g (2 * k + 2) * Xn (2 * (k + 1)) = (α * β) * Xn (2 * k) + ((n : ℂ) * β) * Xprev (2 * k)
      rw [hXn_even (k + 1), hXn_even k, hXp_even k]
      by_cases hkn : n ≤ k + 1
      · simp only [hkn, ↓reduceIte]
        have hf : g (2 * k + 2) * fProd f (k + 1) = ((k + 1 : ℕ) : ℂ) * β * fProd f k := by
          unfold fProd; rw [Finset.prod_range_succ, ← mul_assoc, mul_comm (g _), mul_assoc,
            show 2 * (k + 1) = 2 * k + 2 by omega, satisfiesAngleComm_mul_eq hfg k]; ring
        have hLHS : g (2 * k + 2) * (α ^ (k + 1 - n) / ((k + 1 - n).factorial : ℂ) *
            fProd f (k + 1)) = ((k + 1 : ℕ) : ℂ) * β *
            (α ^ (k + 1 - n) / ((k + 1 - n).factorial : ℂ) * fProd f k) := by
          calc _ = α ^ (k + 1 - n) / ((k + 1 - n).factorial : ℂ) *
                (g (2 * k + 2) * fProd f (k + 1)) := by ring
            _ = _ := by rw [hf]; ring
        rw [hLHS, show ((k + 1 : ℕ) : ℂ) = ((k + 1 - n : ℕ) : ℂ) + (n : ℂ) from by
          exact_mod_cast (Nat.sub_add_cancel hkn).symm, add_mul, add_mul]
        congr 1
        · by_cases hlt : n ≤ k
          · simp only [hlt, ↓reduceIte, show k + 1 - n = (k - n) + 1 by omega, pow_succ,
              Nat.factorial_succ, Nat.cast_mul]
            have h1 : (((k - n) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h2 : ((k - n).factorial : ℂ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [h1, h2]
          · simp [hlt, show k + 1 - n = 0 by omega]
        · cases n with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel, show m ≤ k by omega, ↓reduceIte,
              show k + 1 - (m + 1) = k - m by omega]
      · simp [hkn, show ¬ n ≤ k by omega, show ¬ n - 1 ≤ k by omega]
    · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega, hXn_odd (k + 1), mul_zero]
      change (0 : ℂ) = (α * β) * Xn (2 * k + 1) + ((n : ℂ) * β) * Xprev (2 * k + 1)
      rw [hXn_odd k, hXp_odd k]; ring
  exact ⟨mem_gL2Op_domain_iff.mpr <| (ell2_summable_norm_sq rhs).congr fun j ↦ by
    rw [← hcoord j, norm_mul, mul_pow], by ext j; rw [gL2Op_apply]; exact hcoord j⟩

theorem numberOp_fR2Op_pow_genSuperCoherent {f : ℕ → ℂ} (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0)
    {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) (n : ℕ) :
    let Xn := (fR2Op f).pow n ⟨genSuperCoherent f hf0 hMf α hα,
      (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα n).1⟩
    let Xnext := (fR2Op f).pow (n + 1) ⟨genSuperCoherent f hf0 hMf α hα,
      (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα (n + 1)).1⟩
    ∃ hN : Xn ∈ numberOp.domain, numberOp ⟨Xn, hN⟩ = (2 * (n : ℂ)) • Xn + (2 * α) • Xnext := by
  obtain ⟨hXn, hXn_odd, hXn_even⟩ := genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα n
  obtain ⟨_, hXs_odd, hXs_even⟩ := genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα (n + 1)
  have hN : (fR2Op f).pow n ⟨genSuperCoherent f hf0 hMf α hα, hXn⟩ ∈ numberOp.domain := by
    have hdom := lemma_4_10_domain hf0 hMf hα 1 n
    rw [LinearPMap.pow_one, opComp_domain, mem_opCompDomain_iff] at hdom
    exact hdom.2
  refine ⟨hN, ?_⟩
  ext j
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]
    change ((2 * k : ℕ) : ℂ) * _ = (2 * (n : ℂ)) * _ + (2 * α) * _
    rw [hXn_even k, hXs_even k]
    by_cases hkn : n ≤ k
    · by_cases hks : n + 1 ≤ k
      · simp only [hkn, hks, ↓reduceIte]
        rw [show ((2 * k : ℕ) : ℂ) = 2 * (n : ℂ) + 2 * ((k - n : ℕ) : ℂ) from by
          exact_mod_cast (show 2 * k = 2 * n + 2 * (k - n) by omega), add_mul]
        congr 1
        rw [show k - n = (k - (n + 1)) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have h1 : (((k - (n + 1)) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : ((k - (n + 1)).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1, h2]
      · obtain rfl : k = n := by omega
        simp [show ¬ (k + 1 ≤ k) by omega]
    · simp [hkn, show ¬ (n + 1 ≤ k) by omega]
  · change ((2 * k + 1 : ℕ) : ℂ) * _ = (2 * (n : ℂ)) * _ + (2 * α) * _
    rw [hXn_odd k, hXs_odd k]; ring

/-- **Lemma 4.12 (`\label{ev_gL0}`, Part 1)**:
For all `l, m, n ∈ ℕ` and `|α| < M_f`,
`ξ_{α, f} ∈ D((g_{N+2} L²)^l N^m (f_N (L*)²)^n)`. -/
theorem lemma_4_11_domain {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β)
    (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) (l m n : ℕ) :
    genSuperCoherent f hf0 hMf α hα ∈
      (opComp ((gL2Op g).pow l) (opComp (numberOp.pow m) ((fR2Op f).pow n))).domain := by
  let X : ℕ → ell2 := fun k ↦ (fR2Op f).pow k
    ⟨genSuperCoherent f hf0 hMf α hα, (genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα k).1⟩
  let S : Submodule ℂ ell2 := Submodule.span ℂ (Set.range X)
  have hS_N : ∀ v ∈ S, ∃ h : v ∈ numberOp.domain, numberOp ⟨v, h⟩ ∈ S :=
    mapsTo_span_of_gens fun _ ⟨k, hk⟩ ↦ by
      subst hk; obtain ⟨hN, hNeq⟩ := numberOp_fR2Op_pow_genSuperCoherent hf0 hMf hα k
      exact ⟨hN, hNeq ▸ S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
        (S.smul_mem _ (Submodule.subset_span ⟨k + 1, rfl⟩))⟩
  have hS_Y : ∀ v ∈ S, ∃ h : v ∈ (gL2Op g).domain, gL2Op g ⟨v, h⟩ ∈ S :=
    mapsTo_span_of_gens fun _ ⟨k, hk⟩ ↦ by
      subst hk; obtain ⟨hY, hYeq⟩ := gL2Op_fR2Op_pow_genSuperCoherent hfg hf0 hMf hα k
      exact ⟨hY, hYeq ▸ S.add_mem (S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩))
        (S.smul_mem _ (Submodule.subset_span ⟨k - 1, rfl⟩))⟩
  have hiter : ∀ (A : ell2 →ₗ.[ℂ] ell2), (∀ v ∈ S, ∃ h : v ∈ A.domain, A ⟨v, h⟩ ∈ S) →
      ∀ k v, v ∈ S → ∃ h : v ∈ (A.pow k).domain, A.pow k ⟨v, h⟩ ∈ S := fun A hA k ↦ by
    induction k with
    | zero => intro v hv; exact ⟨by rw [LinearPMap.pow_domain, LinearPMap.domainPow_zero]; exact
        Submodule.mem_top, by rw [LinearPMap.pow_zero_apply]; exact hv⟩
    | succ k ih =>
      intro v hv; obtain ⟨h1, hv1⟩ := hA v hv; obtain ⟨hk, hvk⟩ := ih _ hv1
      exact ⟨by rw [LinearPMap.pow_domain, LinearPMap.mem_domainPow_succ]; exact ⟨h1, hk⟩,
        by rw [LinearPMap.pow_succ_apply]; exact hvk⟩
  obtain ⟨hNm, hNm_S⟩ := hiter numberOp hS_N m _ (Submodule.subset_span ⟨n, rfl⟩)
  obtain ⟨hYl, _⟩ := hiter (gL2Op g) hS_Y l _ hNm_S
  exact mem_opCompDomain_iff.mpr
    ⟨mem_opCompDomain_iff.mpr ⟨(genSuperCoherent_mem_fR2Op_pow_domain hf0 hMf hα n).1, hNm⟩, hYl⟩

/-- **Lemma 4.12 (`\label{ev_gL0}`, eq. `\label{t1}`)**:
`ξ_{α, f}` is an eigenvector of `g_{N+2} L²` with eigenvalue `α β`. -/
theorem lemma_4_11_eigenvec {f g : ℕ → ℂ} {β : ℂ} (hfg : SatisfiesAngleComm f g β)
    (hf0 : ∀ n ≥ 1, f (2 * n) ≠ 0) {Mf : ℝ≥0∞}
    (hMf : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) / ‖f (2 * n)‖)) atTop (𝓝 Mf))
    {α : ℂ} (hα : ENNReal.ofReal ‖α‖ < Mf) :
    ∃ h : genSuperCoherent f hf0 hMf α hα ∈ (gL2Op g).domain,
      gL2Op g ⟨genSuperCoherent f hf0 hMf α hα, h⟩ =
        (α * β) • genSuperCoherent f hf0 hMf α hα := by
  obtain ⟨hY, hYeq⟩ := gL2Op_fR2Op_pow_genSuperCoherent hfg hf0 hMf hα 0
  refine ⟨hY, ?_⟩
  change gL2Op g ⟨(fR2Op f).pow 0 ⟨genSuperCoherent f hf0 hMf α hα, _⟩, hY⟩ = _
  rw [hYeq]; simp only [Nat.cast_zero, zero_mul, zero_smul, add_zero]; rfl

end Papers.arxiv_2404_12286

end
