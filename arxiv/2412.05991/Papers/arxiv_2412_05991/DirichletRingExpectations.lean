module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2412_05991.DirichletRingOperators

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Dirichlet-Ring Eigenstates and Interaction Expectations

Formalizes Subsections 4.3 and 5.3 of `arXiv:2412.05991v1` (lines 740–745 and 847–865) under
standard Lean axioms:

* Extended Dirichlet-ring operator `dirichletRingOp`, finite-support restrictions
  `dirichletRingFinOp` / `dirichletRingFinCore`, and formal adjoint `dirichletRingAdjCore`.
* Eigenstate identities on $|s\rangle$ and $|s, \vec{\mu}\rangle$, plus the $\vec{\mu} = 0$
  reduction.
* Dirichlet interaction expectation and total Hamiltonian
  expectation.

Self-adjointness and Friedrichs extensions of these interaction Hamiltonians appear in
`InteractionSelfAdjointness`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 4.3 and 5.3.

## Formalization Notes

None.
-/
public section

noncomputable section

open Complex Filter Finset Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Private arithmetic, operator-linearity, and sector helpers -/

private lemma star_pnat_cpow_neg_exp (k : ℕ+) (s : ℂ) :
    star ((k : ℂ) ^ (-s)) = (k : ℂ) ^ (-star s) := by
  have harg : ((k : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm
  rw [← Complex.ofReal_natCast, Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

private lemma pnat_cpow_neg_add_exp (k : ℕ+) (s s' : ℂ) :
    (k : ℂ) ^ (-s') * (k : ℂ) ^ (-s) = (k : ℂ) ^ (-(s + s')) := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  rw [← Complex.cpow_add _ _ hk]; congr 1; ring

private lemma divExact_mul_right_exp (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private lemma annihilNat_zero_coe (k : ℕ+) (h : (0 : BosonFock) ∈ annihilNatDomain k) :
    (annihilNat k ⟨0, h⟩ : BosonFock) = 0 := by
  have hz : (⟨0, (annihilNat_domain k).symm ▸ h⟩ : (annihilNat k).domain) = 0 := Subtype.ext rfl
  exact (congrArg (fun x ↦ (annihilNat k x : BosonFock)) hz).trans ((annihilNat k).map_zero)

private lemma annihilNat_add_coe (k : ℕ+) {u v : BosonFock} (hu : u ∈ annihilNatDomain k)
    (hv : v ∈ annihilNatDomain k) (huv : u + v ∈ annihilNatDomain k) :
    (annihilNat k ⟨u + v, huv⟩ : BosonFock) =
      annihilNat k ⟨u, hu⟩ + annihilNat k ⟨v, hv⟩ :=
  (annihilNat k).map_add ⟨u, (annihilNat_domain k).symm ▸ hu⟩
    ⟨v, (annihilNat_domain k).symm ▸ hv⟩

private lemma annihilNat_smul_coe (k : ℕ+) (c : ℂ) {v : BosonFock}
    (hv : v ∈ annihilNatDomain k) (hcv : c • v ∈ annihilNatDomain k) :
    (annihilNat k ⟨c • v, hcv⟩ : BosonFock) = c • annihilNat k ⟨v, hv⟩ :=
  (annihilNat k).map_smul c ⟨v, (annihilNat_domain k).symm ▸ hv⟩

private lemma createNat_zero_coe (k : ℕ+) (h : (0 : BosonFock) ∈ createNatDomain k) :
    (createNat k ⟨0, h⟩ : BosonFock) = 0 := by
  have hz : (⟨0, (createNat_domain k).symm ▸ h⟩ : (createNat k).domain) = 0 := Subtype.ext rfl
  exact (congrArg (fun x ↦ (createNat k x : BosonFock)) hz).trans ((createNat k).map_zero)

private lemma createNat_add_coe (k : ℕ+) {u v : BosonFock} (hu : u ∈ createNatDomain k)
    (hv : v ∈ createNatDomain k) (huv : u + v ∈ createNatDomain k) :
    (createNat k ⟨u + v, huv⟩ : BosonFock) = createNat k ⟨u, hu⟩ + createNat k ⟨v, hv⟩ :=
  (createNat k).map_add ⟨u, (createNat_domain k).symm ▸ hu⟩
    ⟨v, (createNat_domain k).symm ▸ hv⟩

private lemma createNat_smul_coe (k : ℕ+) (c : ℂ) {v : BosonFock}
    (hv : v ∈ createNatDomain k) (hcv : c • v ∈ createNatDomain k) :
    (createNat k ⟨c • v, hcv⟩ : BosonFock) = c • createNat k ⟨v, hv⟩ :=
  (createNat k).map_smul c ⟨v, (createNat_domain k).symm ▸ hv⟩

/-- Every basis ket `ket k` belongs to `fockFinSpan`. -/
theorem ket_mem_fockFinSpan (k : ℕ+) : ket k ∈ fockFinSpan :=
  (mem_fockFinSpan_iff (ket k)).mpr <| (Set.finite_singleton k).subset fun j hj ↦ by
    rw [Set.mem_singleton_iff]
    by_contra hjk
    exact hj (by simp [ket_apply, hjk])

private lemma fockFinSpan_eq_span : fockFinSpan = Submodule.span ℂ (Set.range ket) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_fockFinSpan k)
  intro v hv
  have hfin := (mem_fockFinSpan_iff v).mp hv
  have hsum : HasSum (fun k : ℕ+ ↦ v k • ket k) (∑ k ∈ hfin.toFinset, v k • ket k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hk' : v k = 0 := by_contra fun hne ↦ hk (hfin.mem_toFinset.mpr hne)
      simp [hk']
  rw [(hasSum_ket_repr v).unique hsum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (v k) (Submodule.subset_span ⟨k, rfl⟩)

private lemma exists_finset_annihilNat_zero {v : BosonFock} (hv : v ∈ fockFinSpan) :
    ∃ K : Finset ℕ+, ∀ k ∉ K,
      (annihilNat k ⟨v, fockFinSpan_le_annihilNatDomain k hv⟩ : BosonFock) = 0 := by
  have hmain : ∀ u (hu : u ∈ Submodule.span ℂ (Set.range ket)), ∃ K : Finset ℕ+, ∀ k ∉ K,
      (annihilNat k ⟨u, fockFinSpan_le_annihilNatDomain k (fockFinSpan_eq_span.symm ▸ hu)⟩ :
        BosonFock) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hx =>
        rcases hx with ⟨m, rfl⟩
        refine ⟨pnatDivisors m, fun k hk ↦ ?_⟩
        rw [annihilNat_ket, dite_eq_right (mem_pnatDivisors_iff.not.mp hk)]
    | zero => exact ⟨∅, fun k _ ↦ annihilNat_zero_coe k _⟩
    | add _ _ hu1 hu2 ih1 ih2 =>
        rcases ih1 with ⟨K1, hK1⟩; rcases ih2 with ⟨K2, hK2⟩
        refine ⟨K1 ∪ K2, fun k hk ↦ ?_⟩
        rw [annihilNat_add_coe k
            (fockFinSpan_le_annihilNatDomain k (fockFinSpan_eq_span.symm ▸ hu1))
            (fockFinSpan_le_annihilNatDomain k (fockFinSpan_eq_span.symm ▸ hu2)) _,
          hK1 k (fun h ↦ hk (Finset.subset_union_left h)),
          hK2 k (fun h ↦ hk (Finset.subset_union_right h)), add_zero]
    | smul c _ hu1 ih1 =>
        rcases ih1 with ⟨K1, hK1⟩
        refine ⟨K1, fun k hk ↦ ?_⟩
        rw [annihilNat_smul_coe k c
            (fockFinSpan_le_annihilNatDomain k (fockFinSpan_eq_span.symm ▸ hu1)) _,
          hK1 k hk, smul_zero]
  exact hmain v (fockFinSpan_eq_span ▸ hv)

private lemma inner_eq_inner_sectorProj_of_mem {n : ℕ} {u : BosonFock}
    (hu : u ∈ particleSector n) (w : BosonFock) :
    ⟪u, sectorProj n w⟫_ℂ = ⟪u, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [sectorProj_apply, RCLike.inner_apply, RCLike.inner_apply]
  split_ifs with h
  · rfl
  · simp [hu k h]

private lemma inner_sectorProj_eq_of_mem {n : ℕ} {w : BosonFock}
    (hw : w ∈ particleSector n) (u : BosonFock) :
    ⟪u, w⟫_ℂ = ⟪sectorProj n u, w⟫_ℂ := by
  rw [← inner_conj_symm u w, ← inner_eq_inner_sectorProj_of_mem hw u, inner_conj_symm]

private lemma tsum_smul_const_boson (g : ℕ+ → ℂ) (hg : Summable g) (v : BosonFock) :
    (∑' k : ℕ+, g k • v) = (∑' k : ℕ+, g k) • v :=
  hg.tsum_smul_const v

/-! ### Part 1: Extended Dirichlet-ring operator, finite-support operators, and adjoints -/

/-- Maximal domain of the extended Dirichlet-ring operator
$\hat{F}_s = \sum_{k=1}^\infty f(k) k^{-s} \hat{a}_k$. -/
def dirichletRingDomain (f : ℕ+ → ℂ) (s : ℂ) : Submodule ℂ BosonFock where
  carrier := { v : BosonFock | ∃ hv : ∀ k : ℕ+, v ∈ annihilNatDomain k,
    Summable (fun k : ℕ+ ↦ ‖(f k * (k : ℂ) ^ (-s)) • (annihilNat k ⟨v, hv k⟩ : BosonFock)‖) }
  zero_mem' := ⟨fun k ↦ (annihilNatDomain k).zero_mem, by
    refine summable_zero.congr fun k ↦ ?_
    rw [annihilNat_zero_coe, smul_zero, norm_zero]⟩
  add_mem' {u v} hu hv := by
    rcases hu with ⟨hau, hsu⟩; rcases hv with ⟨hav, hsv⟩
    refine ⟨fun k ↦ (annihilNatDomain k).add_mem (hau k) (hav k), ?_⟩
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsu.add hsv)
    rw [annihilNat_add_coe k (hau k) (hav k), smul_add]
    exact norm_add_le _ _
  smul_mem' c {v} hv := by
    rcases hv with ⟨hav, hsv⟩
    refine ⟨fun k ↦ (annihilNatDomain k).smul_mem c (hav k), ?_⟩
    refine (hsv.mul_left ‖c‖).congr fun k ↦ ?_
    rw [annihilNat_smul_coe k c (hav k), smul_comm (f k * (k : ℂ) ^ (-s)) c,
      norm_smul, norm_smul, norm_smul]

@[simp] theorem mem_dirichletRingDomain_iff (f : ℕ+ → ℂ) (s : ℂ) (v : BosonFock) :
    v ∈ dirichletRingDomain f s ↔ ∃ hv : ∀ k : ℕ+, v ∈ annihilNatDomain k,
      Summable (fun k : ℕ+ ↦
        ‖(f k * (k : ℂ) ^ (-s)) • (annihilNat k ⟨v, hv k⟩ : BosonFock)‖) := Iff.rfl

/-- Extended Dirichlet-ring operator $\hat{F}_s = \sum_{k=1}^\infty f(k) k^{-s} \hat{a}_k$
on `dirichletRingDomain f s`. -/
def dirichletRingOp (f : ℕ+ → ℂ) (s : ℂ) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := dirichletRingDomain f s
  toFun :=
    { toFun := fun v ↦
        let hv := ((mem_dirichletRingDomain_iff f s v.1).mp v.2).choose
        ∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNat k ⟨v.1, hv k⟩ : BosonFock)
      map_add' := fun u v ↦ by
        have hu := (mem_dirichletRingDomain_iff f s u.1).mp u.2
        have hv := (mem_dirichletRingDomain_iff f s v.1).mp v.2
        have huv := (mem_dirichletRingDomain_iff f s (u + v).1).mp (u + v).2
        dsimp only
        rw [← hu.choose_spec.of_norm.tsum_add hv.choose_spec.of_norm]
        refine tsum_congr fun k ↦ ?_
        change (f k * (k : ℂ) ^ (-s)) •
            (annihilNat k ⟨u.1 + v.1, huv.choose k⟩ : BosonFock) = _
        rw [annihilNat_add_coe k (hu.choose k) (hv.choose k), smul_add]
      map_smul' := fun c v ↦ by
        have hv := (mem_dirichletRingDomain_iff f s v.1).mp v.2
        have hcv := (mem_dirichletRingDomain_iff f s (c • v).1).mp (c • v).2
        dsimp only
        rw [RingHom.id_apply, ← hv.choose_spec.of_norm.tsum_const_smul c]
        refine tsum_congr fun k ↦ ?_
        change (f k * (k : ℂ) ^ (-s)) •
            (annihilNat k ⟨c • v.1, hcv.choose k⟩ : BosonFock) = _
        rw [annihilNat_smul_coe k c (hv.choose k), smul_comm (f k * (k : ℂ) ^ (-s)) c] }

@[simp] theorem dirichletRingOp_domain (f : ℕ+ → ℂ) (s : ℂ) :
    (dirichletRingOp f s).domain = dirichletRingDomain f s := by rfl

theorem dirichletRingOp_apply (f : ℕ+ → ℂ) (s : ℂ) {v : BosonFock}
    (hv : v ∈ (dirichletRingOp f s).domain) (ha : ∀ k : ℕ+, v ∈ annihilNatDomain k) :
    dirichletRingOp f s ⟨v, hv⟩ =
      ∑' k : ℕ+, (f k * (k : ℂ) ^ (-s)) • (annihilNat k ⟨v, ha k⟩ : BosonFock) := by rfl

/-- `dirichletRingOp f s` extends the Fock-core operator `dirichletRingCore f s`. -/
theorem dirichletRingCore_le_dirichletRingOp (f : ℕ+ → ℂ) (s : ℂ) :
    dirichletRingCore f s ≤ dirichletRingOp f s := by
  refine ⟨fun v hv ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [dirichletRingCore_domain] at hv
    obtain ⟨K, hK⟩ := exists_finset_annihilNat_zero hv
    rw [dirichletRingOp_domain, mem_dirichletRingDomain_iff]
    refine ⟨fun k ↦ fockFinSpan_le_annihilNatDomain k hv,
      summable_of_ne_finset_zero (s := K) fun k hk ↦ ?_⟩
    rw [hK k hk, smul_zero, norm_zero]
  · rcases x with ⟨v, hv⟩
    rcases y with ⟨w, hw⟩
    dsimp only at hxy
    subst hxy
    have hv' : v ∈ fockFinSpan := by rw [← dirichletRingCore_domain f s]; exact hv
    have hv_eq : (⟨v, hv⟩ : (dirichletRingCore f s).domain) =
        ⟨v, (dirichletRingCore_domain f s).symm ▸ hv'⟩ := Subtype.ext rfl
    rw [hv_eq, dirichletRingCore_apply f s ⟨v, hv'⟩,
      dirichletRingOp_apply f s hw fun k ↦ fockFinSpan_le_annihilNatDomain k hv']

/-- Finite-support Dirichlet-ring endomorphism
$\hat{F}_{s, K} = \sum_{k \in K} f(k) k^{-s} \hat{a}_k$ on `fockFinSpan`. -/
def dirichletRingFinEndo (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : Module.End ℂ fockFinSpan :=
  ∑ k ∈ K, (f k * (k : ℂ) ^ (-s)) • annihilNatFinEndo k

@[simp] theorem dirichletRingFinEndo_coe (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) (v : fockFinSpan) :
    (dirichletRingFinEndo f s K v : BosonFock) = ∑ k ∈ K, (f k * (k : ℂ) ^ (-s)) •
      (annihilNat k ⟨v.1, fockFinSpan_le_annihilNatDomain k v.2⟩ : BosonFock) := by
  rw [dirichletRingFinEndo, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, annihilNatFinEndo_coe]

/-- Finite-support formal-adjoint endomorphism
$\hat{F}_{s, K}^\dagger = \sum_{k \in K} \overline{f(k)} k^{-s^*} \hat{a}_k^\dagger$
on `fockFinSpan`. -/
def dirichletRingAdjEndo (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : Module.End ℂ fockFinSpan :=
  ∑ k ∈ K, (star (f k) * (k : ℂ) ^ (-star s)) • createNatFinEndo k

@[simp] theorem dirichletRingAdjEndo_coe (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) (v : fockFinSpan) :
    (dirichletRingAdjEndo f s K v : BosonFock) = ∑ k ∈ K, (star (f k) * (k : ℂ) ^ (-star s)) •
      (createNat k ⟨v.1, fockFinSpan_le_createNatDomain k v.2⟩ : BosonFock) := by
  rw [dirichletRingAdjEndo, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, createNatFinEndo_coe]

/-- Finite-support Dirichlet-ring partial operator $\hat{F}_{s, K}$ on `fockFinSpan`. -/
def dirichletRingFinCore (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := fockFinSpan
  toFun := fockFinSpan.subtype.comp (dirichletRingFinEndo f s K)

@[simp] theorem dirichletRingFinCore_domain (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletRingFinCore f s K).domain = fockFinSpan := by rfl

@[simp] theorem dirichletRingFinCore_apply (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+)
    {v : BosonFock} (hv : v ∈ fockFinSpan) :
    dirichletRingFinCore f s K ⟨v, (dirichletRingFinCore_domain f s K).symm ▸ hv⟩ =
      ∑ k ∈ K, (f k * (k : ℂ) ^ (-s)) •
        (annihilNat k ⟨v, fockFinSpan_le_annihilNatDomain k hv⟩ : BosonFock) :=
  dirichletRingFinEndo_coe f s K ⟨v, hv⟩

/-- Formal adjoint core operator $\hat{F}_{s, K}^\dagger$ on `fockFinSpan`. -/
def dirichletRingAdjCore (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := fockFinSpan
  toFun := fockFinSpan.subtype.comp (dirichletRingAdjEndo f s K)

@[simp] theorem dirichletRingAdjCore_domain (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletRingAdjCore f s K).domain = fockFinSpan := by rfl

@[simp] theorem dirichletRingAdjCore_apply (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+)
    {v : BosonFock} (hv : v ∈ fockFinSpan) :
    dirichletRingAdjCore f s K ⟨v, (dirichletRingAdjCore_domain f s K).symm ▸ hv⟩ =
      ∑ k ∈ K, (star (f k) * (k : ℂ) ^ (-star s)) •
        (createNat k ⟨v, fockFinSpan_le_createNatDomain k hv⟩ : BosonFock) :=
  dirichletRingAdjEndo_coe f s K ⟨v, hv⟩

/-- When `f` vanishes outside `K`, `dirichletRingFinCore f s K` coincides with
`dirichletRingCore f s`. -/
theorem dirichletRingFinCore_eq_dirichletRingCore {f : ℕ+ → ℂ} {K : Finset ℕ+}
    (hf : ∀ k ∉ K, f k = 0) (s : ℂ) :
    dirichletRingFinCore f s K = dirichletRingCore f s := by
  refine LinearPMap.ext
      ((dirichletRingFinCore_domain f s K).trans (dirichletRingCore_domain f s).symm)
      fun v hv1 hv2 ↦ ?_
  have hv' : v ∈ fockFinSpan := by rw [← dirichletRingFinCore_domain f s K]; exact hv1
  have h1 : (⟨v, hv1⟩ : (dirichletRingFinCore f s K).domain) =
      ⟨v, by rw [dirichletRingFinCore_domain]; exact hv'⟩ := Subtype.ext rfl
  have h2 : (⟨v, hv2⟩ : (dirichletRingCore f s).domain) =
      ⟨v, by rw [dirichletRingCore_domain]; exact hv'⟩ := Subtype.ext rfl
  rw [h1, h2, dirichletRingFinCore_apply f s K hv', dirichletRingCore_apply f s ⟨v, hv'⟩]
  exact (tsum_eq_sum fun k hk ↦ by rw [hf k hk, zero_mul, zero_smul]).symm

/-- Formal adjointness between `dirichletRingFinCore f s K` and `dirichletRingAdjCore f s K`. -/
theorem isFormalAdjoint_dirichletRingFinCore_dirichletRingAdjCore (f : ℕ+ → ℂ) (s : ℂ)
    (K : Finset ℕ+) :
    (dirichletRingFinCore f s K).IsFormalAdjoint (dirichletRingAdjCore f s K) := by
  intro ⟨u, hu'⟩ ⟨v, hv'⟩
  have hu : u ∈ fockFinSpan := by rw [← dirichletRingFinCore_domain f s K]; exact hu'
  have hv : v ∈ fockFinSpan := by rw [← dirichletRingAdjCore_domain f s K]; exact hv'
  have hu0 : (⟨u, hu'⟩ : (dirichletRingFinCore f s K).domain) =
      ⟨u, (dirichletRingFinCore_domain f s K).symm ▸ hu⟩ := Subtype.ext rfl
  have hv0 : (⟨v, hv'⟩ : (dirichletRingAdjCore f s K).domain) =
      ⟨v, (dirichletRingAdjCore_domain f s K).symm ▸ hv⟩ := Subtype.ext rfl
  rw [hu0, hv0, dirichletRingFinCore_apply f s K hu, dirichletRingAdjCore_apply f s K hv,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner := inner_annihilNat_eq_inner_createNat k
    ⟨u, (annihilNat_domain k).symm ▸ fockFinSpan_le_annihilNatDomain k hu⟩
    ⟨v, (createNat_domain k).symm ▸ fockFinSpan_le_createNatDomain k hv⟩
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_mul, star_pnat_cpow_neg_exp]
  rw [mul_comm ((k : ℂ) ^ (-star s)) (star (f k))]
  exact congrArg (fun z ↦ (star (f k) * (k : ℂ) ^ (-star s)) * z) hinner

/-- Maximal finite-sum Dirichlet operator $\hat{F}_{s, K}$ on $\bigcap_{k \in K} D(\hat{a}_k)$. -/
def dirichletRingFinOp (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := ⨅ k ∈ K, annihilNatDomain k
  toFun :=
    { toFun := fun v ↦ ∑ k ∈ K.attach, (f k.1 * (k.1 : ℂ) ^ (-s)) •
        (annihilNat k.1 ⟨v.1, (Submodule.mem_iInf _).mp
          ((Submodule.mem_iInf _).mp v.2 k.1) k.2⟩ : BosonFock)
      map_add' := fun _ _ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add]; congr 1
        exact annihilNat_add_coe k.1 _ _ _
      map_smul' := fun c _ ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_comm]; congr 1
        exact annihilNat_smul_coe k.1 c _ _ }

@[simp] theorem dirichletRingFinOp_domain (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletRingFinOp f s K).domain = ⨅ k ∈ K, annihilNatDomain k := by rfl

theorem dirichletRingFinOp_apply (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) {v : BosonFock}
    (hv : v ∈ (dirichletRingFinOp f s K).domain) (ha : ∀ k ∈ K, v ∈ annihilNatDomain k) :
    dirichletRingFinOp f s K ⟨v, hv⟩ =
      ∑ k ∈ K.attach, (f k.1 * (k.1 : ℂ) ^ (-s)) •
        (annihilNat k.1 ⟨v, ha k.1 k.2⟩ : BosonFock) := by rfl

/-- Maximal finite-sum adjoint operator $\hat{F}_{s, K}^\dagger$ on
$\bigcap_{k \in K} D(\hat{a}_k^\dagger)$. -/
def dirichletRingAdjOp (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := ⨅ k ∈ K, createNatDomain k
  toFun :=
    { toFun := fun v ↦ ∑ k ∈ K.attach, (star (f k.1) * (k.1 : ℂ) ^ (-star s)) •
        (createNat k.1 ⟨v.1, (Submodule.mem_iInf _).mp
          ((Submodule.mem_iInf _).mp v.2 k.1) k.2⟩ : BosonFock)
      map_add' := fun _ _ ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add]; congr 1
        exact createNat_add_coe k.1 _ _ _
      map_smul' := fun c _ ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [smul_comm]; congr 1
        exact createNat_smul_coe k.1 c _ _ }

@[simp] theorem dirichletRingAdjOp_domain (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletRingAdjOp f s K).domain = ⨅ k ∈ K, createNatDomain k := by rfl

theorem dirichletRingAdjOp_apply (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) {v : BosonFock}
    (hv : v ∈ (dirichletRingAdjOp f s K).domain) (hc : ∀ k ∈ K, v ∈ createNatDomain k) :
    dirichletRingAdjOp f s K ⟨v, hv⟩ =
      ∑ k ∈ K.attach, (star (f k.1) * (k.1 : ℂ) ^ (-star s)) •
        (createNat k.1 ⟨v, hc k.1 k.2⟩ : BosonFock) := by rfl

theorem dirichletRingFinCore_le_dirichletRingFinOp (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    dirichletRingFinCore f s K ≤ dirichletRingFinOp f s K := by
  refine ⟨fun v hv ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [dirichletRingFinCore_domain] at hv
    rw [dirichletRingFinOp_domain]
    exact (Submodule.mem_iInf _).mpr fun k ↦
      (Submodule.mem_iInf _).mpr fun _ ↦ fockFinSpan_le_annihilNatDomain k hv
  · rcases x with ⟨v, hv⟩
    rcases y with ⟨w, hw⟩
    dsimp only at hxy
    subst hxy
    have hv' : v ∈ fockFinSpan := by rw [← dirichletRingFinCore_domain f s K]; exact hv
    have hv_eq : (⟨v, hv⟩ : (dirichletRingFinCore f s K).domain) =
        ⟨v, (dirichletRingFinCore_domain f s K).symm ▸ hv'⟩ := Subtype.ext rfl
    rw [hv_eq, dirichletRingFinCore_apply f s K hv',
      dirichletRingFinOp_apply f s K hw fun k _ ↦ fockFinSpan_le_annihilNatDomain k hv']
    exact (Finset.sum_attach K fun k ↦ (f k * (k : ℂ) ^ (-s)) •
      (annihilNat k ⟨v, fockFinSpan_le_annihilNatDomain k hv'⟩ : BosonFock)).symm

theorem dirichletRingOp_le_dirichletRingFinOp {f : ℕ+ → ℂ} {K : Finset ℕ+}
    (hf : ∀ k ∉ K, f k = 0) (s : ℂ) :
    dirichletRingOp f s ≤ dirichletRingFinOp f s K := by
  refine ⟨fun v hv ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [dirichletRingOp_domain, mem_dirichletRingDomain_iff] at hv
    rw [dirichletRingFinOp_domain]
    exact (Submodule.mem_iInf _).mpr fun k ↦ (Submodule.mem_iInf _).mpr fun _ ↦ hv.choose k
  · have hx : x.1 ∈ dirichletRingDomain f s := by rw [← dirichletRingOp_domain f s]; exact x.2
    have ha := ((mem_dirichletRingDomain_iff f s x.1).mp hx).choose
    have hy : x.1 ∈ (dirichletRingFinOp f s K).domain := hxy ▸ y.2
    have hy_eq : y = ⟨x.1, hy⟩ := Subtype.ext hxy.symm
    rw [hy_eq, dirichletRingOp_apply f s x.2 ha,
      dirichletRingFinOp_apply f s K hy fun k _ ↦ ha k,
      Finset.sum_attach K fun k ↦ (f k * (k : ℂ) ^ (-s)) •
        (annihilNat k ⟨x.1, ha k⟩ : BosonFock)]
    exact tsum_eq_sum fun k hk ↦ by rw [hf k hk, zero_mul, zero_smul]

theorem isFormalAdjoint_dirichletRingFinOp_dirichletRingAdjOp (f : ℕ+ → ℂ) (s : ℂ)
    (K : Finset ℕ+) :
    (dirichletRingFinOp f s K).IsFormalAdjoint (dirichletRingAdjOp f s K) := by
  intro u v
  have hu' : u.1 ∈ ⨅ k ∈ K, annihilNatDomain k := by
    rw [← dirichletRingFinOp_domain f s K]; exact u.2
  have hv' : v.1 ∈ ⨅ k ∈ K, createNatDomain k := by
    rw [← dirichletRingAdjOp_domain f s K]; exact v.2
  have ha : ∀ k ∈ K, u.1 ∈ annihilNatDomain k := fun k hk ↦
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hu' k) hk
  have hc : ∀ k ∈ K, v.1 ∈ createNatDomain k := fun k hk ↦
    (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hv' k) hk
  rw [dirichletRingFinOp_apply f s K u.2 ha, dirichletRingAdjOp_apply f s K v.2 hc,
    sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner := inner_annihilNat_eq_inner_createNat k.1
    ⟨u.1, (annihilNat_domain k.1).symm ▸ ha k.1 k.2⟩
    ⟨v.1, (createNat_domain k.1).symm ▸ hc k.1 k.2⟩
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_mul, star_pnat_cpow_neg_exp]
  rw [mul_comm ((k.1 : ℂ) ^ (-star s)) (star (f k.1))]
  exact congrArg (fun z ↦ (star (f k.1) * (k.1 : ℂ) ^ (-star s)) * z) hinner

/-! ### Part 2: Eigenstate equations `\label{D_f_on_s}` and `\label{Df_on_Us}` -/

/-- Domain membership $|s\rangle \in D(\hat{F}_{s'})$ when $\mathrm{Re}(s) > 1/2$ and
$\sum_k f(k) k^{-(s+s')}$ converges absolutely. -/
theorem ncs_mem_dirichletRingDomain (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    ncs s ∈ (dirichletRingOp f s').domain := by
  rw [dirichletRingOp_domain, mem_dirichletRingDomain_iff]
  refine ⟨fun k ↦ ncs_mem_annihilNatDomain hs k, ?_⟩
  rw [lSeriesSummable_pnatToNatSeq_iff] at hL
  refine hL.congr fun k ↦ ?_
  rw [annihilNat_ncs hs k, smul_smul, mul_assoc (f k), pnat_cpow_neg_add_exp, norm_smul,
    norm_ncs hs, mul_one, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos), Complex.neg_re]

/-- Eigenstate identity $\hat{F}_{s'} |s\rangle = \tilde{f}(s+s') |s\rangle$. -/
theorem dirichletRingOp_ncs (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    dirichletRingOp f s' ⟨ncs s, ncs_mem_dirichletRingDomain f hs hL⟩ =
      LSeries (pnatToNatSeq f) (s + s') • ncs s := by
  rw [dirichletRingOp_apply f s' _ fun k ↦ ncs_mem_annihilNatDomain hs k]
  have hsum_c : Summable (fun k : ℕ+ ↦ f k * (k : ℂ) ^ (-(s + s'))) := by
    rw [← summable_norm_iff]
    rw [lSeriesSummable_pnatToNatSeq_iff] at hL
    refine hL.congr fun k ↦ ?_
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos), Complex.neg_re]
  calc (∑' k : ℕ+, (f k * (k : ℂ) ^ (-s')) •
          (annihilNat k ⟨ncs s, ncs_mem_annihilNatDomain hs k⟩ : BosonFock))
    _ = ∑' k : ℕ+, (f k * (k : ℂ) ^ (-(s + s'))) • ncs s := by
        refine tsum_congr fun k ↦ ?_
        rw [annihilNat_ncs hs k, smul_smul, mul_assoc (f k), pnat_cpow_neg_add_exp]
    _ = (∑' k : ℕ+, f k * (k : ℂ) ^ (-(s + s'))) • ncs s :=
        tsum_smul_const_boson _ hsum_c (ncs s)
    _ = LSeries (pnatToNatSeq f) (s + s') • ncs s := by
        rw [LSeries_pnatToNatSeq_eq_tsum]

/-- Domain membership $|s, \vec{\mu}\rangle \in D(\hat{F}_{s'})$ under absolute convergence
of $\sum_n f(n) n^{-(s+s')}$. -/
theorem phaseNcs_mem_dirichletRingDomain (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    phaseNcs s μ ∈ (dirichletRingOp f s').domain := by
  rw [dirichletRingOp_domain, mem_dirichletRingDomain_iff]
  refine ⟨fun k ↦ phaseNcs_mem_annihilNatDomain hs μ k, ?_⟩
  rw [lSeriesSummable_pnatToNatSeq_iff] at hL
  refine hL.congr fun k ↦ ?_
  rw [annihilNat_phaseNcs hs μ k, smul_smul, norm_smul, norm_phaseNcs hs μ, mul_one,
    ← mul_assoc, mul_assoc (f k), pnat_cpow_neg_add_exp, norm_mul, norm_mul,
    norm_torusChar_apply, mul_one, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr k.pos), Complex.neg_re]

/-- Summability of the phase-twisted Dirichlet series
$\sum_n f(n) n^{-(s+s')} e^{2\pi i \vec{n}\cdot\vec{\mu}}$ under `LSeriesSummable`. -/
theorem summable_phaseDirichlet (f : ℕ+ → ℂ) {s s' : ℂ} (μ : PrimeTorus)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    Summable (fun n : ℕ+ ↦ f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ) := by
  rw [lSeriesSummable_pnatToNatSeq_iff] at hL
  refine Summable.of_norm ?_
  refine hL.congr fun n ↦ ?_
  rw [norm_mul, norm_mul, norm_torusChar_apply, mul_one, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr n.pos), Complex.neg_re]

/-- Generalized eigenstate equation:
$\hat{F}_{s'} |s, \vec{\mu}\rangle =
\left(\sum_n f(n) n^{-(s+s')} e^{2\pi i \vec{n}\cdot\vec{\mu}}\right) |s, \vec{\mu}\rangle$. -/
theorem dirichletRingOp_phaseNcs (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩ =
      (∑' n : ℕ+, f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ) •
        phaseNcs s μ := by
  rw [dirichletRingOp_apply f s' _ fun k ↦ phaseNcs_mem_annihilNatDomain hs μ k]
  calc (∑' k : ℕ+, (f k * (k : ℂ) ^ (-s')) •
          (annihilNat k ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ k⟩ : BosonFock))
    _ = ∑' k : ℕ+, (f k * (k : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos k) μ) • phaseNcs s μ := by
        refine tsum_congr fun k ↦ ?_
        rw [annihilNat_phaseNcs hs μ k, smul_smul]
        congr 1; rw [mul_assoc, ← mul_assoc ((k : ℂ) ^ (-s')), pnat_cpow_neg_add_exp]; ring
    _ = (∑' n : ℕ+, f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ) •
          phaseNcs s μ :=
        tsum_smul_const_boson _ (summable_phaseDirichlet f μ hL) (phaseNcs s μ)

/-- Specialization of `\label{Df_on_Us}` at $\vec{\mu} = 0$, recovering `\label{D_f_on_s}`. -/
theorem dirichletRingOp_phaseNcs_zero (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    dirichletRingOp f s' ⟨phaseNcs s 0, phaseNcs_mem_dirichletRingDomain f hs 0 hL⟩ =
      LSeries (pnatToNatSeq f) (s + s') • ncs s := by
  rw [dirichletRingOp_phaseNcs f hs 0 hL]
  simp_rw [torusChar_eval_zero, mul_one, phaseNcs_zero, LSeries_pnatToNatSeq_eq_tsum]

theorem phaseNcs_mem_dirichletRingFinOp_domain (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (K : Finset ℕ+) :
    phaseNcs s μ ∈ (dirichletRingFinOp f s' K).domain := by
  rw [dirichletRingFinOp_domain]
  exact (Submodule.mem_iInf _).mpr fun k ↦
    (Submodule.mem_iInf _).mpr fun _ ↦ phaseNcs_mem_annihilNatDomain hs μ k

theorem phaseNcs_mem_dirichletRingAdjOp_domain (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (K : Finset ℕ+) :
    phaseNcs s μ ∈ (dirichletRingAdjOp f s' K).domain := by
  rw [dirichletRingAdjOp_domain]
  exact (Submodule.mem_iInf _).mpr fun k ↦
    (Submodule.mem_iInf _).mpr fun _ ↦ phaseNcs_mem_createNatDomain hs μ k

theorem dirichletRingFinOp_phaseNcs (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (K : Finset ℕ+) :
    dirichletRingFinOp f s' K ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingFinOp_domain f hs μ K⟩ =
      (∑ k ∈ K, f k * (k : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos k) μ) • phaseNcs s μ := by
  rw [dirichletRingFinOp_apply f s' K _ fun k _ ↦ phaseNcs_mem_annihilNatDomain hs μ k,
    Finset.sum_attach K fun k ↦ (f k * (k : ℂ) ^ (-s')) •
      (annihilNat k ⟨phaseNcs s μ, phaseNcs_mem_annihilNatDomain hs μ k⟩ : BosonFock),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [annihilNat_phaseNcs hs μ k, smul_smul]
  congr 1; rw [mul_assoc, ← mul_assoc ((k : ℂ) ^ (-s')), pnat_cpow_neg_add_exp]; ring

theorem dirichletRingFinOp_phaseNcs_mem_dirichletRingAdjOp_domain (f : ℕ+ → ℂ) {s s' : ℂ}
    (hs : 1 / 2 < s.re) (μ : PrimeTorus) (K : Finset ℕ+) :
    (dirichletRingFinOp f s' K ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingFinOp_domain f hs μ K⟩ :
        BosonFock) ∈ (dirichletRingAdjOp f s' K).domain := by
  rw [dirichletRingFinOp_phaseNcs f hs μ K]
  exact (dirichletRingAdjOp f s' K).domain.smul_mem _
    (phaseNcs_mem_dirichletRingAdjOp_domain f hs μ K)

/-! ### Part 3: Dirichlet interaction and Hamiltonian expectations -/

/-- Squared-norm expectation:
$\|\hat{F}_{s'} |s, \vec{\mu}\rangle\|^2 =
\left|\sum_n f(n) n^{-(s+s')} e^{2\pi i \vec{n}\cdot\vec{\mu}}\right|^2$. -/
theorem norm_sq_dirichletRingOp_phaseNcs (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    ‖(dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩ :
        BosonFock)‖ ^ 2 =
      ‖∑' n : ℕ+, f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ‖ ^ 2 := by
  rw [dirichletRingOp_phaseNcs f hs μ hL, norm_smul, norm_phaseNcs hs μ, mul_one]

/-- Inner-product expectation:
$\langle \hat{F}_{s'} |s, \vec{\mu}\rangle, \hat{F}_{s'} |s, \vec{\mu}\rangle \rangle =
\left|\sum_n f(n) n^{-(s+s')} e^{2\pi i \vec{n}\cdot\vec{\mu}}\right|^2$. -/
theorem inner_self_dirichletRingOp_phaseNcs (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    ⟪(dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩ :
        BosonFock),
      dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩⟫_ℂ =
      ((‖∑' n : ℕ+, f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [dirichletRingOp_phaseNcs f hs μ hL, inner_self_eq_norm_sq_to_K, norm_smul, norm_phaseNcs hs μ,
    mul_one]
  push_cast; rfl

/-- Exact $\langle s, \vec{\mu} | \hat{F}_{s', K}^\dagger \hat{F}_{s', K} | s, \vec{\mu}\rangle$
expectation for finitely supported Dirichlet interactions. -/
theorem inner_phaseNcs_dirichletRingAdjOp_finOp (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re)
    (μ : PrimeTorus) (K : Finset ℕ+) :
    ⟪phaseNcs s μ, dirichletRingAdjOp f s' K
      ⟨dirichletRingFinOp f s' K ⟨phaseNcs s μ,
          phaseNcs_mem_dirichletRingFinOp_domain f hs μ K⟩,
        dirichletRingFinOp_phaseNcs_mem_dirichletRingAdjOp_domain f hs μ K⟩⟫_ℂ =
      ((‖∑ k ∈ K, f k * (k : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos k) μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← isFormalAdjoint_dirichletRingFinOp_dirichletRingAdjOp f s' K
      ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingFinOp_domain f hs μ K⟩
      ⟨dirichletRingFinOp f s' K ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingFinOp_domain f hs μ K⟩,
        dirichletRingFinOp_phaseNcs_mem_dirichletRingAdjOp_domain f hs μ K⟩,
    inner_self_eq_norm_sq_to_K, dirichletRingFinOp_phaseNcs f hs μ K, norm_smul,
    norm_phaseNcs hs μ, mul_one]
  push_cast; rfl

/-- Total Hamiltonian expectation convergence in $|s, \vec{\mu}\rangle$ for any
real polynomial `P` with `P.coeff 0 = 0` and any `LSeriesSummable` coefficient sequence `f`. -/
theorem hasSum_dirichletInteractionExpectation_phaseNcs {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0)
    (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    HasSum (fun n : ℕ+ ↦
        ⟪phaseNcs s μ, wickPolyOp P n ⟨phaseNcs s μ, phaseNcs_mem_wickPolyOp_domain hs μ P n⟩⟫_ℂ)
      (∑' n : ℕ+, ((P.eval ((n : ℝ) ^ (-2 * s.re)) : ℝ) : ℂ)) ∧
      ⟪(dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩ :
          BosonFock),
        dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩⟫_ℂ =
      ((‖∑' n : ℕ+, f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ‖ ^ 2 : ℝ) : ℂ) :=
  ⟨hasSum_inner_phaseNcs_wickPolyOp hP0 hs μ, inner_self_dirichletRingOp_phaseNcs f hs μ hL⟩

/-- Exact total Hamiltonian expectation value for
$\mathcal{H}_{f, s', \vec{\mu}, \mathrm{Poly}} =
\sum_n \mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:) + \hat{F}_{s'}^\dagger \hat{F}_{s'}$
in the generalized NCS $|s, \vec{\mu}\rangle$. -/
theorem dirichletInteractionExpectation_phaseNcs {P : Polynomial ℝ} (hP0 : P.coeff 0 = 0)
    (f : ℕ+ → ℂ) {s s' : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus)
    (hL : LSeriesSummable (pnatToNatSeq f) (s + s')) :
    (∑' n : ℕ+,
        ⟪phaseNcs s μ, wickPolyOp P n ⟨phaseNcs s μ, phaseNcs_mem_wickPolyOp_domain hs μ P n⟩⟫_ℂ) +
      ⟪(dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩ :
          BosonFock),
        dirichletRingOp f s' ⟨phaseNcs s μ, phaseNcs_mem_dirichletRingDomain f hs μ hL⟩⟫_ℂ =
      (∑' n : ℕ+, ((P.eval ((n : ℝ) ^ (-2 * s.re)) : ℝ) : ℂ)) +
      ((‖∑' n : ℕ+, f n * (n : ℂ) ^ (-(s + s')) * torusChar (pnatToQPos n) μ‖ ^ 2 : ℝ) : ℂ) := by
  rw [(hasSum_inner_phaseNcs_wickPolyOp hP0 hs μ).tsum_eq,
    inner_self_dirichletRingOp_phaseNcs f hs μ hL]


end Papers.arxiv_2412_05991

end
