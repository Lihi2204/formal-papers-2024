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


public import PaperLib.Analysis.UnboundedOperator.Friedrichs
public import Papers.arxiv_2412_05991.DirichletRingExpectations

/-!
# Self-Adjointness of Dirichlet and Wick Interaction Hamiltonians

Formalizes the self-adjointness assertions from Subsection 5.3 (line 864) of
`arXiv:2412.05991v1` under standard Lean axioms:

* Canonical Friedrichs self-adjoint extension of finite-support interactions
  $\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ on `fockFinSpan`.
* Essential self-adjointness of diagonal Wick-polynomial cores on `fockFinSpan`.
* Sector norm bounds for `annihilNat` / `createNat` and essential self-adjointness of
  $C_s^\dagger C_s$ and homogeneous-sector $\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ on
  `finiteParticleSpan`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsection 5.3 (lines 860–865).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Finset Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Private arithmetic, operator-linearity, and sector helpers -/

private lemma star_pnat_cpow_neg_isa (k : ℕ+) (s : ℂ) :
    star ((k : ℂ) ^ (-s)) = (k : ℂ) ^ (-star s) := by
  have harg : ((k : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  symm
  rw [← Complex.ofReal_natCast, Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

private lemma divExact_mul_right_isa (k n : ℕ+) : PNat.divExact (k * n) n = k :=
  mul_left_cancel (a := n) ((PNat.mul_div_exact (dvd_mul_left n k)).trans (mul_comm k n))

private lemma annihilNat_add_coe_isa (k : ℕ+) {u v : BosonFock} (hu : u ∈ annihilNatDomain k)
    (hv : v ∈ annihilNatDomain k) (huv : u + v ∈ annihilNatDomain k) :
    (annihilNat k ⟨u + v, huv⟩ : BosonFock) =
      annihilNat k ⟨u, hu⟩ + annihilNat k ⟨v, hv⟩ :=
  (annihilNat k).map_add ⟨u, (annihilNat_domain k).symm ▸ hu⟩
    ⟨v, (annihilNat_domain k).symm ▸ hv⟩

private lemma annihilNat_smul_coe_isa (k : ℕ+) (c : ℂ) {v : BosonFock}
    (hv : v ∈ annihilNatDomain k) (hcv : c • v ∈ annihilNatDomain k) :
    (annihilNat k ⟨c • v, hcv⟩ : BosonFock) = c • annihilNat k ⟨v, hv⟩ :=
  (annihilNat k).map_smul c ⟨v, (annihilNat_domain k).symm ▸ hv⟩

private lemma createNat_add_coe_isa (k : ℕ+) {u v : BosonFock} (hu : u ∈ createNatDomain k)
    (hv : v ∈ createNatDomain k) (huv : u + v ∈ createNatDomain k) :
    (createNat k ⟨u + v, huv⟩ : BosonFock) = createNat k ⟨u, hu⟩ + createNat k ⟨v, hv⟩ :=
  (createNat k).map_add ⟨u, (createNat_domain k).symm ▸ hu⟩
    ⟨v, (createNat_domain k).symm ▸ hv⟩

private lemma createNat_smul_coe_isa (k : ℕ+) (c : ℂ) {v : BosonFock}
    (hv : v ∈ createNatDomain k) (hcv : c • v ∈ createNatDomain k) :
    (createNat k ⟨c • v, hcv⟩ : BosonFock) = c • createNat k ⟨v, hv⟩ :=
  (createNat k).map_smul c ⟨v, (createNat_domain k).symm ▸ hv⟩

private lemma fockFinSpan_eq_span_isa : fockFinSpan = Submodule.span ℂ (Set.range ket) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ ket_mem_fockFinSpan k)
  intro v hv
  have hfin := (mem_fockFinSpan_iff v).mp hv
  have hsum : HasSum (fun k : ℕ+ ↦ v k • ket k) (∑ k ∈ hfin.toFinset, v k • ket k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      have hk' : v k = 0 := by_contra fun hne ↦ hk (hfin.mem_toFinset.mpr hne)
      simp [hk']
  rw [(hasSum_ket_repr v).unique hsum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ (v k) (Submodule.subset_span ⟨k, rfl⟩)

private lemma inner_eq_inner_sectorProj_of_mem_isa {n : ℕ} {u : BosonFock}
    (hu : u ∈ particleSector n) (w : BosonFock) :
    ⟪u, sectorProj n w⟫_ℂ = ⟪u, w⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [sectorProj_apply, RCLike.inner_apply, RCLike.inner_apply]
  split_ifs with h
  · rfl
  · simp [hu k h]

private lemma inner_sectorProj_eq_of_mem_isa {n : ℕ} {w : BosonFock}
    (hw : w ∈ particleSector n) (u : BosonFock) :
    ⟪u, w⟫_ℂ = ⟪sectorProj n u, w⟫_ℂ := by
  rw [← inner_conj_symm u w, ← inner_eq_inner_sectorProj_of_mem_isa hw u, inner_conj_symm]

/-! ### Part 4A: Friedrichs extension of finite-support interaction
$\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ -/

/-- Endomorphism $\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ on `fockFinSpan`. -/
def dirichletInteractionFinEndo (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) : Module.End ℂ fockFinSpan :=
  dirichletRingAdjEndo f s K * dirichletRingFinEndo f s K

/-- Finite-support interaction partial operator $\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$
on `fockFinSpan`. -/
def dirichletInteractionFinCore (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    BosonFock →ₗ.[ℂ] BosonFock where
  domain := fockFinSpan
  toFun := fockFinSpan.subtype.comp (dirichletInteractionFinEndo f s K)

@[simp] theorem dirichletInteractionFinCore_domain (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletInteractionFinCore f s K).domain = fockFinSpan := by rfl

theorem dirichletRingFinCore_mem_fockFinSpan (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+)
    {v : BosonFock} (hv : v ∈ fockFinSpan) :
    (dirichletRingFinCore f s K ⟨v, (dirichletRingFinCore_domain f s K).symm ▸ hv⟩ :
      BosonFock) ∈ fockFinSpan := by
  rw [dirichletRingFinCore_apply f s K hv]
  refine fockFinSpan.sum_mem fun k _ ↦ fockFinSpan.smul_mem _ ?_
  rw [← annihilNatFinEndo_coe k ⟨v, hv⟩]
  exact (annihilNatFinEndo k ⟨v, hv⟩).2

theorem dirichletInteractionFinCore_apply (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+)
    {v : BosonFock} (hv : v ∈ fockFinSpan) :
    dirichletInteractionFinCore f s K
        ⟨v, (dirichletInteractionFinCore_domain f s K).symm ▸ hv⟩ =
      dirichletRingAdjCore f s K
        ⟨(dirichletRingFinCore f s K ⟨v, (dirichletRingFinCore_domain f s K).symm ▸ hv⟩ :
            BosonFock),
          (dirichletRingAdjCore_domain f s K).symm ▸
            dirichletRingFinCore_mem_fockFinSpan f s K hv⟩ := by
  have hfin : (dirichletRingFinCore f s K ⟨v, (dirichletRingFinCore_domain f s K).symm ▸ hv⟩ :
      BosonFock) = (dirichletRingFinEndo f s K ⟨v, hv⟩ : BosonFock) := by
    rw [dirichletRingFinCore_apply f s K hv, dirichletRingFinEndo_coe]
  have hadj : (⟨(dirichletRingFinCore f s K
      ⟨v, (dirichletRingFinCore_domain f s K).symm ▸ hv⟩ : BosonFock),
      (dirichletRingAdjCore_domain f s K).symm ▸
        dirichletRingFinCore_mem_fockFinSpan f s K hv⟩ :
      (dirichletRingAdjCore f s K).domain) =
      ⟨(dirichletRingFinEndo f s K ⟨v, hv⟩ : BosonFock),
        (dirichletRingAdjCore_domain f s K).symm ▸ (dirichletRingFinEndo f s K ⟨v, hv⟩).2⟩ :=
    Subtype.ext hfin
  rw [hadj, dirichletRingAdjCore_apply f s K (dirichletRingFinEndo f s K ⟨v, hv⟩).2]
  change ((dirichletRingAdjEndo f s K (dirichletRingFinEndo f s K ⟨v, hv⟩) : fockFinSpan) :
      BosonFock) = _
  rw [dirichletRingAdjEndo_coe]

theorem inner_dirichletInteractionFinCore (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+)
    (u v : (dirichletInteractionFinCore f s K).domain) :
    ⟪(u : BosonFock), dirichletInteractionFinCore f s K v⟫_ℂ =
      ⟪(dirichletRingFinCore f s K
          ⟨u.1, (dirichletRingFinCore_domain f s K).symm ▸
            (dirichletInteractionFinCore_domain f s K) ▸ u.2⟩ : BosonFock),
        dirichletRingFinCore f s K
          ⟨v.1, (dirichletRingFinCore_domain f s K).symm ▸
            (dirichletInteractionFinCore_domain f s K) ▸ v.2⟩⟫_ℂ := by
  rcases u with ⟨u, hu'⟩
  rcases v with ⟨v, hv'⟩
  have hu : u ∈ fockFinSpan := by rw [← dirichletInteractionFinCore_domain f s K]; exact hu'
  have hv : v ∈ fockFinSpan := by rw [← dirichletInteractionFinCore_domain f s K]; exact hv'
  have hv0 : (⟨v, hv'⟩ : (dirichletInteractionFinCore f s K).domain) =
      ⟨v, (dirichletInteractionFinCore_domain f s K).symm ▸ hv⟩ := Subtype.ext rfl
  change ⟪u, dirichletInteractionFinCore f s K ⟨v, hv'⟩⟫_ℂ = _
  rw [hv0, dirichletInteractionFinCore_apply f s K hv]
  exact (isFormalAdjoint_dirichletRingFinCore_dirichletRingAdjCore f s K
    ⟨u, (dirichletRingFinCore_domain f s K).symm ▸ hu⟩
    ⟨_, (dirichletRingAdjCore_domain f s K).symm ▸
      dirichletRingFinCore_mem_fockFinSpan f s K hv⟩).symm

theorem isFormalAdjoint_dirichletInteractionFinCore (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletInteractionFinCore f s K).IsFormalAdjoint (dirichletInteractionFinCore f s K) := by
  intro u v
  rw [← inner_conj_symm, inner_dirichletInteractionFinCore f s K v u, inner_conj_symm,
    ← inner_dirichletInteractionFinCore f s K u v]

theorem isNonnegative_dirichletInteractionFinCore (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    (dirichletInteractionFinCore f s K).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  intro x
  rw [inner_dirichletInteractionFinCore f s K x x, inner_self_eq_norm_sq_to_K]
  norm_cast; exact sq_nonneg _

/-- Self-adjointness of the canonical Friedrichs extension of
$\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ for every finite support `K : Finset ℕ+`. -/
theorem isSelfAdjoint_friedrichsExtension_dirichletInteractionFin (f : ℕ+ → ℂ) (s : ℂ)
    (K : Finset ℕ+) :
    IsSelfAdjoint (LinearPMap.friedrichsExtension (dirichletInteractionFinCore f s K)
      (isFormalAdjoint_dirichletInteractionFinCore f s K)
      (isNonnegative_dirichletInteractionFinCore f s K)) :=
  LinearPMap.isSelfAdjoint_friedrichsExtension _ dense_fockFinSpan _ _

theorem le_friedrichsExtension_dirichletInteractionFin (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) :
    dirichletInteractionFinCore f s K ≤
      LinearPMap.friedrichsExtension (dirichletInteractionFinCore f s K)
        (isFormalAdjoint_dirichletInteractionFinCore f s K)
        (isNonnegative_dirichletInteractionFinCore f s K) :=
  LinearPMap.le_friedrichsExtension _ dense_fockFinSpan _ _

theorem isNonnegative_friedrichsExtension_dirichletInteractionFin (f : ℕ+ → ℂ) (s : ℂ)
    (K : Finset ℕ+) :
    (LinearPMap.friedrichsExtension (dirichletInteractionFinCore f s K)
      (isFormalAdjoint_dirichletInteractionFinCore f s K)
      (isNonnegative_dirichletInteractionFinCore f s K)).IsNonnegative :=
  LinearPMap.hasLowerBound_friedrichsExtension _ dense_fockFinSpan _ _

/-! ### Part 4B: Essential self-adjointness of diagonal Wick-polynomial cores on `fockFinSpan` -/

/-- Exact real eigenvalue of $(\hat{a}_n^\dagger)^m \hat{a}_n^m$ on the basis ket $|k\rangle$. -/
def wickMonomialEig (n : ℕ+) (m : ℕ) (k : ℕ+) : ℝ :=
  if n ^ m ∣ k then (factWeight k / factWeight (PNat.divExact k (n ^ m))) ^ 2 else 0

/-- Exact real eigenvalue of $\mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:)$ on $|k\rangle$. -/
def wickPolyEig (P : Polynomial ℝ) (n k : ℕ+) : ℝ :=
  ∑ m ∈ P.support, P.coeff m * wickMonomialEig n m k

private lemma wickMonomialOp_ket (n : ℕ+) (m : ℕ) (k : ℕ+) :
    wickMonomialOp n m ⟨ket k, (wickMonomialOp_domain n m).symm ▸
        (mem_wickMonomialDomain_iff n m (ket k)).mpr ⟨ket_mem_annihilNatDomain (n ^ m) k,
          annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k⟩⟩ =
      ((wickMonomialEig n m k : ℝ) : ℂ) • ket k := by
  have hdom : (⟨ket k, (wickMonomialOp_domain n m).symm ▸
      (mem_wickMonomialDomain_iff n m (ket k)).mpr ⟨ket_mem_annihilNatDomain (n ^ m) k,
        annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k⟩⟩ :
      (wickMonomialOp n m).domain) =
      ⟨ket k, (mem_wickMonomialOp_domain_iff n m (ket k)).mpr
        ⟨ket_mem_annihilNatDomain (n ^ m) k,
          annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k⟩⟩ := Subtype.ext rfl
  rw [hdom, wickMonomialOp_apply n m (ket_mem_annihilNatDomain (n ^ m) k)
    (annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k), wickMonomialEig]
  by_cases hdiv : n ^ m ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hdiv)]
    have hann : (annihilNat (n ^ m) ⟨ket k, ket_mem_annihilNatDomain (n ^ m) k⟩ : BosonFock) =
        ((factWeight k / factWeight (PNat.divExact k (n ^ m)) : ℝ) : ℂ) •
          ket (PNat.divExact k (n ^ m)) := by
      rw [annihilNat_ket, dite_eq_left hdiv]
    have hc : (⟨annihilNat (n ^ m) ⟨ket k, ket_mem_annihilNatDomain (n ^ m) k⟩,
          (createNat_domain (n ^ m)).symm ▸
            annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k⟩ : (createNat (n ^ m)).domain) =
        ((factWeight k / factWeight (PNat.divExact k (n ^ m)) : ℝ) : ℂ) •
          ⟨ket (PNat.divExact k (n ^ m)),
            (createNat_domain (n ^ m)).symm ▸
              ket_mem_createNatDomain (n ^ m) (PNat.divExact k (n ^ m))⟩ :=
      Subtype.ext hann
    change (createNat (n ^ m) ⟨annihilNat (n ^ m) ⟨ket k, _⟩, _⟩ : BosonFock) = _
    rw [hc, (createNat (n ^ m)).map_smul, createNat_ket,
      (mul_comm _ (n ^ m)).trans (PNat.mul_div_exact hdiv), smul_smul, ← Complex.ofReal_mul, sq]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hdiv h), Complex.ofReal_zero, zero_smul]
    have hann : (annihilNat (n ^ m) ⟨ket k, ket_mem_annihilNatDomain (n ^ m) k⟩ : BosonFock) =
        0 := by
      rw [annihilNat_ket, dite_eq_right hdiv]
    have hz : (⟨annihilNat (n ^ m) ⟨ket k, ket_mem_annihilNatDomain (n ^ m) k⟩,
          (createNat_domain (n ^ m)).symm ▸
            annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k⟩ : (createNat (n ^ m)).domain) =
        0 := Subtype.ext hann
    exact (congrArg (fun x ↦ (createNat (n ^ m) x : BosonFock)) hz).trans
      ((createNat (n ^ m)).map_zero)

theorem fockFinSpan_le_wickMonomialDomain (n : ℕ+) (m : ℕ) :
    fockFinSpan ≤ (wickMonomialOp n m).domain := by
  rw [fockFinSpan_eq_span_isa]
  exact Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ (mem_wickMonomialOp_domain_iff n m (ket k)).mpr
    ⟨ket_mem_annihilNatDomain (n ^ m) k, annihilNat_ket_mem_createNatDomain (n ^ m) (n ^ m) k⟩

theorem fockFinSpan_le_wickPolyOp_domain (P : Polynomial ℝ) (n : ℕ+) :
    fockFinSpan ≤ (wickPolyOp P n).domain := by
  rw [wickPolyOp_domain]
  exact le_iInf fun m ↦ le_iInf fun _ ↦ fockFinSpan_le_wickMonomialDomain n m

private lemma wickPolyOp_ket (P : Polynomial ℝ) (n k : ℕ+) :
    wickPolyOp P n ⟨ket k, fockFinSpan_le_wickPolyOp_domain P n (ket_mem_fockFinSpan k)⟩ =
      ((wickPolyEig P n k : ℝ) : ℂ) • ket k := by
  rw [wickPolyOp_apply P n _ (fun m _ ↦
      fockFinSpan_le_wickMonomialDomain n m (ket_mem_fockFinSpan k)),
    wickPolyEig, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_attach P.support]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [wickMonomialOp_ket, smul_smul, Complex.ofReal_mul]

/-- Core restriction of $(\hat{a}_n^\dagger)^m \hat{a}_n^m$ to `fockFinSpan`. -/
def wickMonomialCore (n : ℕ+) (m : ℕ) : BosonFock →ₗ.[ℂ] BosonFock :=
  (wickMonomialOp n m).domRestrict fockFinSpan

@[simp] theorem wickMonomialCore_domain (n : ℕ+) (m : ℕ) :
    (wickMonomialCore n m).domain = fockFinSpan := by
  rw [wickMonomialCore, LinearPMap.domRestrict_domain,
    inf_eq_left.mpr (fockFinSpan_le_wickMonomialDomain n m)]

theorem wickMonomialCore_apply (n : ℕ+) (m : ℕ) {v : BosonFock} (hv : v ∈ fockFinSpan) :
    wickMonomialCore n m ⟨v, (wickMonomialCore_domain n m).symm ▸ hv⟩ =
      wickMonomialOp n m ⟨v, fockFinSpan_le_wickMonomialDomain n m hv⟩ := by rfl

/-- Core restriction of a finite Wick-ordered polynomial Hamiltonian
$\sum_{n \in S} \mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:)$ to `fockFinSpan`. -/
def wickPolyFinCore (P : Polynomial ℝ) (S : Finset ℕ+) : BosonFock →ₗ.[ℂ] BosonFock where
  domain := fockFinSpan
  toFun :=
    { toFun := fun v ↦ ∑ n ∈ S,
        wickPolyOp P n ⟨v.1, fockFinSpan_le_wickPolyOp_domain P n v.2⟩
      map_add' := fun u v ↦ by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hadd : (⟨(u + v).1, fockFinSpan_le_wickPolyOp_domain P n (u + v).2⟩ :
            (wickPolyOp P n).domain) =
            ⟨u.1, fockFinSpan_le_wickPolyOp_domain P n u.2⟩ +
              ⟨v.1, fockFinSpan_le_wickPolyOp_domain P n v.2⟩ := Subtype.ext rfl
        rw [hadd, (wickPolyOp P n).map_add]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hsm : (⟨(c • v).1, fockFinSpan_le_wickPolyOp_domain P n (c • v).2⟩ :
            (wickPolyOp P n).domain) =
            c • ⟨v.1, fockFinSpan_le_wickPolyOp_domain P n v.2⟩ := Subtype.ext rfl
        rw [hsm, (wickPolyOp P n).map_smul] }

@[simp] theorem wickPolyFinCore_domain (P : Polynomial ℝ) (S : Finset ℕ+) :
    (wickPolyFinCore P S).domain = fockFinSpan := by rfl

theorem wickPolyFinCore_apply (P : Polynomial ℝ) (S : Finset ℕ+) {v : BosonFock}
    (hv : v ∈ fockFinSpan) :
    wickPolyFinCore P S ⟨v, (wickPolyFinCore_domain P S).symm ▸ hv⟩ =
      ∑ n ∈ S, (wickPolyOp P n ⟨v, fockFinSpan_le_wickPolyOp_domain P n hv⟩ : BosonFock) := by rfl

private lemma ket_mem_lpDiagonalOpDomain (Λ : ℕ+ → ℂ) (k : ℕ+) :
    ket k ∈ (MeasureTheory.lpDiagonalOp Λ).domain := by
  rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  refine summable_of_ne_finset_zero (s := {k}) fun j hj ↦ ?_
  rw [Finset.mem_singleton] at hj
  simp [ket_apply, hj]

private lemma lpDiagonalOp_ket (Λ : ℕ+ → ℂ) (k : ℕ+) :
    MeasureTheory.lpDiagonalOp Λ ⟨ket k, ket_mem_lpDiagonalOpDomain Λ k⟩ = Λ k • ket k := by
  ext j
  rw [MeasureTheory.lpDiagonalOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Any partial operator on `fockFinSpan` acting diagonally on `{ket k}` with real eigenvalues
is essentially self-adjoint, with closure equal to `lpDiagonalOp`. -/
theorem isEssentiallySelfAdjoint_of_ket_real_eig {T : BosonFock →ₗ.[ℂ] BosonFock}
    (hdom : T.domain = fockFinSpan) (Λ : ℕ+ → ℝ)
    (heig : ∀ k : ℕ+, T ⟨ket k, hdom.symm ▸ ket_mem_fockFinSpan k⟩ = ((Λ k : ℝ) : ℂ) • ket k) :
    T.IsEssentiallySelfAdjoint := by
  let Λc : ℕ+ → ℂ := fun k ↦ (Λ k : ℂ)
  let D := MeasureTheory.lpDiagonalOp Λc
  have hTD : T ≤ D := by
    have hmain : ∀ u (hu : u ∈ Submodule.span ℂ (Set.range ket)),
        ∃ huD : u ∈ D.domain,
          T ⟨u, hdom.symm ▸ (fockFinSpan_eq_span_isa.symm ▸ hu)⟩ = D ⟨u, huD⟩ := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
          rcases hx with ⟨k, rfl⟩
          exact ⟨ket_mem_lpDiagonalOpDomain Λc k, (heig k).trans (lpDiagonalOp_ket Λc k).symm⟩
      | zero =>
          refine ⟨D.domain.zero_mem, ?_⟩
          have hzT : (⟨0, hdom.symm ▸ fockFinSpan.zero_mem⟩ : T.domain) = 0 := Subtype.ext rfl
          have hzD : (⟨0, D.domain.zero_mem⟩ : D.domain) = 0 := Subtype.ext rfl
          rw [hzT, hzD, T.map_zero, D.map_zero]
      | add u1 u2 hu1 hu2 ih1 ih2 =>
          rcases ih1 with ⟨h1, e1⟩; rcases ih2 with ⟨h2, e2⟩
          refine ⟨D.domain.add_mem h1 h2, ?_⟩
          have haT : (⟨u1 + u2, hdom.symm ▸ fockFinSpan.add_mem (fockFinSpan_eq_span_isa.symm ▸ hu1)
              (fockFinSpan_eq_span_isa.symm ▸ hu2)⟩ : T.domain) =
              ⟨u1, hdom.symm ▸ (fockFinSpan_eq_span_isa.symm ▸ hu1)⟩ +
                ⟨u2, hdom.symm ▸ (fockFinSpan_eq_span_isa.symm ▸ hu2)⟩ := Subtype.ext rfl
          have haD : (⟨u1 + u2, D.domain.add_mem h1 h2⟩ : D.domain) =
              ⟨u1, h1⟩ + ⟨u2, h2⟩ := Subtype.ext rfl
          rw [haT, haD, T.map_add, D.map_add, e1, e2]
      | smul c u1 hu1 ih1 =>
          rcases ih1 with ⟨h1, e1⟩
          refine ⟨D.domain.smul_mem c h1, ?_⟩
          have hsT : (⟨c • u1, hdom.symm ▸ fockFinSpan.smul_mem c
              (fockFinSpan_eq_span_isa.symm ▸ hu1)⟩ : T.domain) =
              c • ⟨u1, hdom.symm ▸ (fockFinSpan_eq_span_isa.symm ▸ hu1)⟩ := Subtype.ext rfl
          have hsD : (⟨c • u1, D.domain.smul_mem c h1⟩ : D.domain) = c • ⟨u1, h1⟩ := Subtype.ext rfl
          rw [hsT, hsD, T.map_smul, D.map_smul, e1]
    refine ⟨fun u hu ↦ (hmain u (fockFinSpan_eq_span_isa ▸ (hdom ▸ hu))).1, fun x y hxy ↦ ?_⟩
    obtain ⟨hyD, heq⟩ := hmain x.1 (fockFinSpan_eq_span_isa ▸ (hdom ▸ x.2))
    rw [heq]; exact congrArg D (Subtype.ext hxy)
  have hDsa : IsSelfAdjoint D := MeasureTheory.isSelfAdjoint_lpDiagonalOp_ofReal Λ
  have hdT : Dense (T.domain : Set BosonFock) := hdom ▸ dense_fockFinSpan
  have hsymT : T.IsFormalAdjoint T := hDsa.isFormalAdjoint.mono hTD hTD
  have hadj_eq : T† = D := by
    refine le_antisymm (LinearPMap.le_of_eqLocus_ge fun y hy ↦ ?_) ?_
    · set w : BosonFock := T† ⟨y, hy⟩
      have hcoord : ∀ k : ℕ+, Λc k * y k = w k := fun k ↦ by
        have hp := LinearPMap.adjoint_isFormalAdjoint hdT ⟨y, hy⟩
          ⟨ket k, hdom.symm ▸ ket_mem_fockFinSpan k⟩
        rw [heig k, inner_smul_right, inner_ket_right, inner_ket_right] at hp
        have hconj := congrArg star hp
        rw [star_star, star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
          at hconj
        exact hconj.symm
      have hyD : y ∈ D.domain := by
        rw [MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]
        have heq_fun : (fun k : ℕ+ ↦ Λc k * y k) = (w : ℕ+ → ℂ) := funext hcoord
        rw [heq_fun]; exact lp.memℓp w
      exact ⟨hy, hyD, lp.ext (funext fun k ↦ (hcoord k).symm)⟩
    · calc D = D† := (LinearPMap.isSelfAdjoint_def.mp hDsa).symm
        _ ≤ T† := LinearPMap.adjoint_antitone hdT hTD
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hdT hsymT, hadj_eq]
  exact hDsa

/-- Essential self-adjointness of each Wick monomial core $(\hat{a}_n^\dagger)^m \hat{a}_n^m$
on `fockFinSpan`. -/
theorem isEssentiallySelfAdjoint_wickMonomialCore (n : ℕ+) (m : ℕ) :
    (wickMonomialCore n m).IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_of_ket_real_eig (wickMonomialCore_domain n m)
    (wickMonomialEig n m) fun k ↦ ?_
  rw [wickMonomialCore_apply n m (ket_mem_fockFinSpan k)]
  exact wickMonomialOp_ket n m k

/-- Essential self-adjointness of any finite diagonal Wick-polynomial Hamiltonian
$\sum_{n \in S} \mathrm{Poly}(:\!\hat{a}_n^\dagger \hat{a}_n\!:)$ on `fockFinSpan`. -/
theorem isEssentiallySelfAdjoint_wickPolyFinCore (P : Polynomial ℝ) (S : Finset ℕ+) :
    (wickPolyFinCore P S).IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_of_ket_real_eig (wickPolyFinCore_domain P S)
    (fun k ↦ ∑ n ∈ S, wickPolyEig P n k) fun k ↦ ?_
  rw [wickPolyFinCore_apply P S (ket_mem_fockFinSpan k)]
  simp_rw [wickPolyOp_ket, Complex.ofReal_sum, Finset.sum_smul]

/-! ### Part 4C: Sector norm bounds for `annihilNat`/`createNat` and essential self-adjointness of
$C_s^\dagger C_s$ and homogeneous-sector $\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ -/

private lemma factorial_add_div_le (a e n : ℕ) (hle : a + e ≤ n) :
    ((a + e).factorial : ℝ) / (a.factorial : ℝ) ≤ (n : ℝ) ^ e := by
  induction e with
  | zero =>
      rw [add_zero, pow_zero, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))]
  | succ e ih =>
      have hle' : a + e ≤ n := by omega
      have hstep : ((a + (e + 1)).factorial : ℝ) / (a.factorial : ℝ) =
          ((a + e + 1 : ℕ) : ℝ) * (((a + e).factorial : ℝ) / (a.factorial : ℝ)) := by
        rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]
      rw [hstep, pow_succ']
      exact mul_le_mul (by exact_mod_cast hle) (ih hle') (by positivity) (Nat.cast_nonneg _)

/-- Exact sector weight bound for `annihilNat k` and `createNat k`: whenever
$\Omega(jk) = n$, $(x_{jk}/x_j)^2 \le n^{\Omega(k)}$. -/
theorem annihilNat_sector_weight_le {j k : ℕ+} {n : ℕ} (hjk : primeOmega (j * k) = n) :
    (factWeight (j * k) / factWeight j) ^ 2 ≤ (n : ℝ) ^ primeOmega k := by
  rw [div_pow, ← pnatFactSq_cast_real (j * k), ← pnatFactSq_cast_real j]
  let S := primeFactorFinset j ∪ primeFactorFinset k
  have hsub_jk : primeFactorFinset (j * k) ⊆ S := fun p hp ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.mul_coe, Nat.Primes.coe_pnat_nat] at hp
    exact (p.prop.dvd_mul.mp hp).elim
      (fun h ↦ Finset.subset_union_left (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr h)))
      (fun h ↦ Finset.subset_union_right (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr h)))
  have hprod_jk : (pnatFactSq (j * k) : ℝ) =
      ∏ p ∈ S, ((primeExp p j + primeExp p k).factorial : ℝ) := by
    rw [pnatFactSq_def, Nat.cast_prod, Finset.prod_subset hsub_jk fun p _ hp ↦ by
      rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp),
        Nat.factorial_zero, Nat.cast_one]]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [primeExp_mul]
  have hprod_j : (pnatFactSq j : ℝ) = ∏ p ∈ S, ((primeExp p j).factorial : ℝ) := by
    rw [pnatFactSq_def, Nat.cast_prod]
    exact Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
      rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp),
        Nat.factorial_zero, Nat.cast_one]
  rw [hprod_jk, hprod_j, ← Finset.prod_div_distrib]
  refine (Finset.prod_le_prod₀ (g := fun p ↦ (n : ℝ) ^ primeExp p k)
      (fun _ _ ↦ by positivity) fun p _ ↦ ?_).trans_eq ?_
  · refine factorial_add_div_le (primeExp p j) (primeExp p k) n ?_
    rw [← primeExp_mul, ← hjk]
    exact primeExp_le_primeOmega p (j * k)
  · rw [Finset.prod_pow_eq_pow_sum,
      ← primeOmega_eq_sum_primeExp_of_subset Finset.subset_union_right]

theorem particleSector_le_annihilNatDomain (k : ℕ+) (n : ℕ) :
    particleSector n ≤ annihilNatDomain k := by
  intro v hv
  rw [mem_annihilNatDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    (((summable_lp_norm_sq v).comp_injective (mul_left_injective k)).mul_left
      ((n : ℝ) ^ primeOmega k))
  dsimp only [Function.comp_apply]
  by_cases hjk : primeOmega (j * k) = n
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (annihilNat_sector_weight_le hjk) (sq_nonneg _)
  · simp [hv (j * k) hjk]

theorem annihilNat_mem_particleSector {k : ℕ+} {n : ℕ} {v : BosonFock}
    (hv : v ∈ particleSector (n + primeOmega k)) :
    (annihilNat k ⟨v, particleSector_le_annihilNatDomain k (n + primeOmega k) hv⟩ : BosonFock) ∈
      particleSector n := fun j hj ↦ by
  rw [show (annihilNat k ⟨v, _⟩ : BosonFock) j = _ from annihilNat_apply k ⟨v, _⟩ j,
    hv (j * k) (by rw [primeOmega_mul]; omega), mul_zero]

theorem annihilNat_mem_particleSector_of_le {k : ℕ+} {n r : ℕ} (hk : primeOmega k = r)
    (hle : r ≤ n) {v : BosonFock} (hv : v ∈ particleSector n) :
    (annihilNat k ⟨v, particleSector_le_annihilNatDomain k n hv⟩ : BosonFock) ∈
      particleSector (n - r) := fun j hj ↦ by
  rw [show (annihilNat k ⟨v, _⟩ : BosonFock) j = _ from annihilNat_apply k ⟨v, _⟩ j,
    hv (j * k) (by rw [primeOmega_mul, hk]; omega), mul_zero]

theorem annihilNat_eq_zero_of_lt_primeOmega {k : ℕ+} {n : ℕ} (hlt : n < primeOmega k)
    {v : BosonFock} (hv : v ∈ particleSector n) :
    (annihilNat k ⟨v, particleSector_le_annihilNatDomain k n hv⟩ : BosonFock) = 0 := by
  ext j
  rw [show (annihilNat k ⟨v, _⟩ : BosonFock) j = _ from annihilNat_apply k ⟨v, _⟩ j,
    hv (j * k) (by rw [primeOmega_mul]; omega), mul_zero, lp.coeFn_zero, Pi.zero_apply]

theorem norm_annihilNat_le_of_mem_particleSector (k : ℕ+) (n : ℕ) (v : particleSector n) :
    ‖(annihilNat k ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩ : BosonFock)‖ ≤
      Real.sqrt ((n : ℝ) ^ primeOmega k) * ‖(v : BosonFock)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (v : BosonFock)),
    ← Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg n) _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (annihilNat k ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (v : BosonFock)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  have hterm : ∀ j : ℕ+,
      ‖(annihilNat k ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩ : BosonFock) j‖ ^ 2 ≤
        (n : ℝ) ^ primeOmega k * ‖(v : BosonFock) (j * k)‖ ^ 2 := fun j ↦ by
    rw [show (annihilNat k ⟨v.1, _⟩ : BosonFock) j = _ from annihilNat_apply k ⟨v.1, _⟩ j,
      norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]
    by_cases hjk : primeOmega (j * k) = n
    · change (factWeight (j * k) / factWeight j) ^ 2 * ‖(v : BosonFock) (j * k)‖ ^ 2 ≤ _
      exact mul_le_mul_of_nonneg_right (annihilNat_sector_weight_le hjk) (sq_nonneg _)
    · simp [v.2 (j * k) hjk]
  refine (Summable.tsum_le_tsum hterm (summable_lp_norm_sq _)
    (((summable_lp_norm_sq (v : BosonFock)).comp_injective
      (mul_left_injective k)).mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum_of_inj (fun j ↦ j * k)
    (mul_left_injective k) (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    ((summable_lp_norm_sq (v : BosonFock)).comp_injective (mul_left_injective k))
    (summable_lp_norm_sq (v : BosonFock))) (pow_nonneg (Nat.cast_nonneg n) _)

theorem particleSector_le_createNatDomain (k : ℕ+) (n : ℕ) :
    particleSector n ≤ createNatDomain k := by
  intro v hv
  rw [mem_createNatDomain_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
    ((summable_lp_norm_sq v).mul_left (((n + primeOmega k : ℕ) : ℝ) ^ primeOmega k))
  by_cases hj : primeOmega j = n
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (annihilNat_sector_weight_le ?_) (sq_nonneg _)
    rw [primeOmega_mul, hj]
  · simp [hv j hj]

theorem createNat_mem_particleSector {k : ℕ+} {n : ℕ} {v : BosonFock} (hv : v ∈ particleSector n) :
    (createNat k ⟨v, particleSector_le_createNatDomain k n hv⟩ : BosonFock) ∈
      particleSector (n + primeOmega k) := fun l hl ↦ by
  rw [show (createNat k ⟨v, _⟩ : BosonFock) l = _ from createNat_apply k ⟨v, _⟩ l]
  split_ifs with hk
  · have hne : primeOmega (PNat.divExact l k) ≠ n := fun h ↦ hl <| by
      have hl_eq : k * PNat.divExact l k = l := PNat.mul_div_exact hk
      rw [← hl_eq, primeOmega_mul, h, add_comm]
    rw [hv _ hne, mul_zero]
  · rfl

theorem norm_createNat_le_of_mem_particleSector (k : ℕ+) (n : ℕ) (v : particleSector n) :
    ‖(createNat k ⟨v.1, particleSector_le_createNatDomain k n v.2⟩ : BosonFock)‖ ≤
      Real.sqrt (((n + primeOmega k : ℕ) : ℝ) ^ primeOmega k) * ‖(v : BosonFock)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg (v : BosonFock)),
    ← Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _)]
  refine Real.sqrt_le_sqrt ?_
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (createNat k ⟨v.1, particleSector_le_createNatDomain k n v.2⟩)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (v : BosonFock)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2, ← tsum_mul_left]
  have hsupp : ∀ l : ℕ+, ¬ k ∣ l →
      ‖(createNat k ⟨v.1, particleSector_le_createNatDomain k n v.2⟩ : BosonFock) l‖ ^ 2 = 0 :=
    fun l hl ↦ by
      rw [show (createNat k ⟨v.1, _⟩ : BosonFock) l = _ from createNat_apply k ⟨v.1, _⟩ l,
        dite_eq_right hl, norm_zero, zero_pow two_ne_zero]
  have htsum_eq : ∑' l : ℕ+,
      ‖(createNat k ⟨v.1, particleSector_le_createNatDomain k n v.2⟩ : BosonFock) l‖ ^ 2 =
      ∑' j : ℕ+,
        ‖(createNat k ⟨v.1, particleSector_le_createNatDomain k n v.2⟩ : BosonFock) (j * k)‖ ^ 2 :=
    ((mul_left_injective k).tsum_eq fun l hl ↦ by
      by_contra hnot
      exact hl (hsupp l fun hkl ↦ hnot ⟨PNat.divExact l k,
        (mul_comm _ _).trans (PNat.mul_div_exact hkl)⟩)).symm
  rw [htsum_eq]
  have hterm : ∀ j : ℕ+,
      ‖(createNat k ⟨v.1, particleSector_le_createNatDomain k n v.2⟩ : BosonFock) (j * k)‖ ^ 2 ≤
        ((n + primeOmega k : ℕ) : ℝ) ^ primeOmega k * ‖(v : BosonFock) j‖ ^ 2 := fun j ↦ by
    rw [show (createNat k ⟨v.1, _⟩ : BosonFock) (j * k) = _ from createNat_apply k ⟨v.1, _⟩ (j * k),
      dite_eq_left (dvd_mul_left k j), divExact_mul_right_isa, norm_mul, mul_pow,
      Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (factWeight_pos _).le (factWeight_pos _).le)]
    by_cases hj : primeOmega j = n
    · change (factWeight (j * k) / factWeight j) ^ 2 * ‖(v : BosonFock) j‖ ^ 2 ≤ _
      refine mul_le_mul_of_nonneg_right (annihilNat_sector_weight_le ?_) (sq_nonneg _)
      rw [primeOmega_mul, hj]
    · simp [v.2 j hj]
  exact Summable.tsum_le_tsum hterm ((summable_lp_norm_sq _).comp_injective (mul_left_injective k))
    ((summable_lp_norm_sq (v : BosonFock)).mul_left _)

/-- Bounded sector annihilation operator $\hat{a}_k(n) : \mathbb{H}^{\odot n} \to_L
\mathbb{H}^{\odot (n - r)}$ when $\Omega(k) = r$ (vanishing for $n < r$). -/
def annihilNatSectorSub (k : ℕ+) (r : ℕ) (hk : primeOmega k = r) (n : ℕ) :
    particleSector n →L[ℂ] particleSector (n - r) :=
  if hle : r ≤ n then
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨annihilNat k ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩,
          annihilNat_mem_particleSector_of_le hk hle v.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (annihilNat_add_coe_isa k _ _ _)
        map_smul' := fun c _ ↦ Subtype.ext (annihilNat_smul_coe_isa k c _ _) }
      (Real.sqrt ((n : ℝ) ^ primeOmega k))
      fun v ↦ norm_annihilNat_le_of_mem_particleSector k n v
  else 0

/-- Bounded sector creation operator $\hat{a}_k^\dagger(n) : \mathbb{H}^{\odot (n - r)} \to_L
\mathbb{H}^{\odot n}$ when $\Omega(k) = r$ (vanishing for $n < r$). -/
def createNatSectorSub (k : ℕ+) (r : ℕ) (hk : primeOmega k = r) (n : ℕ) :
    particleSector (n - r) →L[ℂ] particleSector n :=
  if hle : r ≤ n then
    LinearMap.mkContinuous
      { toFun := fun v ↦ ⟨createNat k ⟨v.1, particleSector_le_createNatDomain k (n - r) v.2⟩,
          by
            have heq : n - r + primeOmega k = n := by omega
            exact Eq.mp (congrArg (fun m ↦ (createNat k
              ⟨v.1, particleSector_le_createNatDomain k (n - r) v.2⟩ : BosonFock) ∈
              particleSector m) heq) (createNat_mem_particleSector v.2)⟩
        map_add' := fun _ _ ↦ Subtype.ext (createNat_add_coe_isa k _ _ _)
        map_smul' := fun c _ ↦ Subtype.ext (createNat_smul_coe_isa k c _ _) }
      (Real.sqrt ((((n - r) + primeOmega k : ℕ) : ℝ) ^ primeOmega k))
      fun v ↦ norm_createNat_le_of_mem_particleSector k (n - r) v
  else 0

@[simp] theorem coe_annihilNatSectorSub (k : ℕ+) (r : ℕ) (hk : primeOmega k = r) (n : ℕ)
    (v : particleSector n) :
    (annihilNatSectorSub k r hk n v : BosonFock) =
      annihilNat k ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩ := by
  rw [annihilNatSectorSub]
  split_ifs with hle
  · rfl
  · exact (annihilNat_eq_zero_of_lt_primeOmega (by omega) v.2).symm

theorem coe_createNatSectorSub_of_le (k : ℕ+) (r : ℕ) (hk : primeOmega k = r) {n : ℕ}
    (hle : r ≤ n) (v : particleSector (n - r)) :
    (createNatSectorSub k r hk n v : BosonFock) =
      createNat k ⟨v.1, particleSector_le_createNatDomain k (n - r) v.2⟩ := by
  rw [createNatSectorSub, dite_eq_left hle]; rfl

theorem annihilNatSectorSub_adjoint (k : ℕ+) (r : ℕ) (hk : primeOmega k = r) (n : ℕ) :
    (annihilNatSectorSub k r hk n).adjoint = createNatSectorSub k r hk n := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (createNatSectorSub k r hk n)
    (annihilNatSectorSub k r hk n)).mpr fun u v ↦ ?_).symm
  by_cases hle : r ≤ n
  · change ⟪(createNatSectorSub k r hk n u : BosonFock), (v : BosonFock)⟫_ℂ =
      ⟪(u : BosonFock), (annihilNatSectorSub k r hk n v : BosonFock)⟫_ℂ
    rw [coe_createNatSectorSub_of_le k r hk hle, coe_annihilNatSectorSub]
    have h : ⟪(annihilNat k ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩ : BosonFock),
        (u : BosonFock)⟫_ℂ =
      ⟪(v : BosonFock), (createNat k
        ⟨u.1, particleSector_le_createNatDomain k (n - r) u.2⟩ : BosonFock)⟫_ℂ :=
      inner_annihilNat_eq_inner_createNat k
        ⟨v.1, particleSector_le_annihilNatDomain k n v.2⟩
        ⟨u.1, particleSector_le_createNatDomain k (n - r) u.2⟩
    rw [← inner_conj_symm _ (v : BosonFock)]
    exact (congrArg (starRingEnd ℂ) h).symm.trans (inner_conj_symm _ _)
  · simp [annihilNatSectorSub, createNatSectorSub, hle]

/-- Algebraic finite-particle subspace $\bigoplus_{n \ge 0}^{\mathrm{alg}} \mathbb{H}^{\odot n}$
inside `BosonFock`. -/
def finiteParticleSpan : Submodule ℂ BosonFock := ⨆ n : ℕ, particleSector n

/-- Norm density of `finiteParticleSpan` in `BosonFock`. -/
theorem dense_finiteParticleSpan : Dense (finiteParticleSpan : Set BosonFock) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (eq_top_iff.mpr top_le_topologicalClosure_iSup_particleSector)

theorem mem_finiteParticleSpan_of_mem_particleSector {n : ℕ} {v : BosonFock}
    (hv : v ∈ particleSector n) : v ∈ finiteParticleSpan := by
  rw [finiteParticleSpan]; exact Submodule.mem_iSup_of_mem n hv

/-- Containment `fockFinSpan ≤ finiteParticleSpan`. -/
theorem fockFinSpan_le_finiteParticleSpan : fockFinSpan ≤ finiteParticleSpan := by
  rw [fockFinSpan_eq_span_isa]
  exact Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸
    mem_finiteParticleSpan_of_mem_particleSector
      ((ket_mem_particleSector_iff k (primeOmega k)).mpr rfl)

private lemma exists_finset_sectorProj_eq_zero {u : BosonFock} (hu : u ∈ finiteParticleSpan) :
    ∃ S : Finset ℕ, ∀ n ∉ S, sectorProj n u = 0 := by
  let T : Submodule ℂ BosonFock :=
    { carrier := {w | ∃ S : Finset ℕ, ∀ n ∉ S, sectorProj n w = 0}
      zero_mem' := ⟨∅, fun n _ ↦ by rw [map_zero]⟩
      add_mem' := fun ⟨S1, hS1⟩ ⟨S2, hS2⟩ ↦ ⟨S1 ∪ S2, fun n hn ↦ by
        rw [map_add, hS1 n (fun h ↦ hn (Finset.subset_union_left h)),
          hS2 n (fun h ↦ hn (Finset.subset_union_right h)), add_zero]⟩
      smul_mem' := fun c _ ⟨S, hS⟩ ↦ ⟨S, fun n hn ↦ by rw [map_smul, hS n hn, smul_zero]⟩ }
  change u ∈ ⨆ n : ℕ, particleSector n at hu
  exact (iSup_le fun n v hv ↦ ⟨{n}, fun m hm ↦ by
    rw [Finset.mem_singleton] at hm
    ext k; rw [sectorProj_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with h
    · exact hv k (fun hkn ↦ hm (h.symm.trans hkn))
    · rfl⟩ : (⨆ n : ℕ, particleSector n) ≤ T) hu

/-- Partial linear operator on `finiteParticleSpan` assembled from bounded sector operators
`B n : particleSector n →L[ℂ] particleSector n`. -/
def sectorDiagOp (B : ∀ n : ℕ, particleSector n →L[ℂ] particleSector n) :
    BosonFock →ₗ.[ℂ] BosonFock where
  domain := finiteParticleSpan
  toFun :=
    { toFun := fun v ↦ ∑' n : ℕ,
        (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock)
      map_add' := fun u v ↦ by
        obtain ⟨Su, hSu⟩ := exists_finset_sectorProj_eq_zero u.2
        obtain ⟨Sv, hSv⟩ := exists_finset_sectorProj_eq_zero v.2
        have hz : ∀ (S : Finset ℕ) (w : BosonFock), (∀ n ∉ S, sectorProj n w = 0) →
            Summable (fun n : ℕ ↦
              (B n ⟨sectorProj n w, sectorProj_mem_particleSector n w⟩ : BosonFock)) :=
          fun S w hw ↦ summable_of_ne_finset_zero (s := S) fun n hn ↦ by
            have h0 : (⟨sectorProj n w, sectorProj_mem_particleSector n w⟩ :
                particleSector n) = 0 := Subtype.ext (hw n hn)
            rw [h0, map_zero, Submodule.coe_zero]
        rw [← (hz Su u.1 hSu).tsum_add (hz Sv v.1 hSv)]
        refine tsum_congr fun n ↦ ?_
        have hadd : (⟨sectorProj n (u + v).1, sectorProj_mem_particleSector n (u + v).1⟩ :
            particleSector n) =
            ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ +
              ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ :=
          Subtype.ext (map_add (sectorProj n) u.1 v.1)
        rw [hadd, map_add, Submodule.coe_add]
      map_smul' := fun c v ↦ by
        obtain ⟨Sv, hSv⟩ := exists_finset_sectorProj_eq_zero v.2
        have hsum_v : Summable (fun n : ℕ ↦
            (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock)) :=
          summable_of_ne_finset_zero (s := Sv) fun n hn ↦ by
            have hz : (⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ :
                particleSector n) = 0 := Subtype.ext (hSv n hn)
            rw [hz, map_zero, Submodule.coe_zero]
        rw [RingHom.id_apply, ← hsum_v.tsum_const_smul c]
        refine tsum_congr fun n ↦ ?_
        have hsm : (⟨sectorProj n (c • v).1, sectorProj_mem_particleSector n (c • v).1⟩ :
            particleSector n) =
            c • ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ :=
          Subtype.ext (map_smul (sectorProj n) c v.1)
        rw [hsm, map_smul, Submodule.coe_smul] }

@[simp] theorem sectorDiagOp_domain (B : ∀ n : ℕ, particleSector n →L[ℂ] particleSector n) :
    (sectorDiagOp B).domain = finiteParticleSpan := by rfl

private lemma sectorDiagOp_apply (B : ∀ n : ℕ, particleSector n →L[ℂ] particleSector n)
    (v : (sectorDiagOp B).domain) :
    (sectorDiagOp B v : BosonFock) =
      ∑' n : ℕ, (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock) := by rfl

theorem sectorDiagOp_apply_of_mem_particleSector
    (B : ∀ n : ℕ, particleSector n →L[ℂ] particleSector n) {n : ℕ} (v : particleSector n) :
    sectorDiagOp B ⟨v.1, (sectorDiagOp_domain B).symm ▸
        mem_finiteParticleSpan_of_mem_particleSector v.2⟩ = (B n v : BosonFock) := by
  rw [sectorDiagOp_apply]
  have hterm : ∀ m ≠ n,
      (B m ⟨sectorProj m v.1, sectorProj_mem_particleSector m v.1⟩ : BosonFock) = 0 := fun m hm ↦ by
    have hz : (⟨sectorProj m v.1, sectorProj_mem_particleSector m v.1⟩ : particleSector m) = 0 := by
      refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
      rw [Submodule.coe_zero, lp.coeFn_zero, Pi.zero_apply, sectorProj_apply]
      split_ifs with hkm
      · exact v.2 k fun hkn ↦ hm (hkm.symm.trans hkn)
      · rfl
    rw [hz, map_zero, Submodule.coe_zero]
  rw [tsum_eq_single n hterm]
  have hpr : (⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : particleSector n) = v := by
    refine Subtype.ext (lp.ext (funext fun k ↦ ?_))
    rw [sectorProj_apply]
    split_ifs with hkn
    · rfl
    · exact (v.2 k hkn).symm
  rw [hpr]

/-- Any sector-diagonal operator on `finiteParticleSpan` whose sector pieces are bounded
self-adjoint and nonnegative is essentially self-adjoint. -/
theorem isEssentiallySelfAdjoint_sectorDiagOp
    (B : ∀ n : ℕ, particleSector n →L[ℂ] particleSector n)
    (hsa : ∀ n : ℕ, IsSelfAdjoint (B n))
    (hnonneg : ∀ n (u : particleSector n), 0 ≤ RCLike.re ⟪(u : BosonFock), (B n u : BosonFock)⟫_ℂ) :
    (sectorDiagOp B).IsEssentiallySelfAdjoint := by
  have hinner_eq : ∀ u v : (sectorDiagOp B).domain,
      ⟪(u : BosonFock), sectorDiagOp B v⟫_ℂ =
        ∑' n : ℕ, ⟪sectorProj n u.1,
          (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock)⟫_ℂ := by
    intro u v
    obtain ⟨Sv, hSv⟩ := exists_finset_sectorProj_eq_zero
      (by rw [← sectorDiagOp_domain B]; exact v.2)
    have hsum_v : Summable (fun n : ℕ ↦
        (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock)) :=
      summable_of_ne_finset_zero (s := Sv) fun n hn ↦ by
        have hz : (⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ :
            particleSector n) = 0 := Subtype.ext (hSv n hn)
        rw [hz, map_zero, Submodule.coe_zero]
    rw [sectorDiagOp_apply]
    change (innerSL ℂ (u : BosonFock)) (∑' n : ℕ,
      (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock)) = _
    rw [← (hsum_v.hasSum.mapL (innerSL ℂ (u : BosonFock))).tsum_eq]
    exact tsum_congr fun n ↦ inner_sectorProj_eq_of_mem_isa (B n ⟨sectorProj n v.1, _⟩).2 u.1
  have hsym : (sectorDiagOp B).IsFormalAdjoint (sectorDiagOp B) := by
    intro u v
    rw [← inner_conj_symm, hinner_eq v u, hinner_eq u v]
    have hterm : ∀ n : ℕ,
        Complex.conjCLE ⟪sectorProj n v.1,
            (B n ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ : BosonFock)⟫_ℂ =
          ⟪sectorProj n u.1,
            (B n ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩ : BosonFock)⟫_ℂ :=
      fun n ↦ by
        change star ⟪sectorProj n v.1,
            (B n ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ : BosonFock)⟫_ℂ = _
        rw [← starRingEnd_apply, inner_conj_symm]
        let un : particleSector n := ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩
        let vn : particleSector n := ⟨sectorProj n v.1, sectorProj_mem_particleSector n v.1⟩
        have hBsa : (B n).adjoint = B n := ContinuousLinearMap.isSelfAdjoint_iff'.mp (hsa n)
        calc ⟪(B n un : BosonFock), (vn : BosonFock)⟫_ℂ
          _ = ⟪B n un, vn⟫_ℂ := rfl
          _ = ⟪un, (B n).adjoint vn⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right (B n) un vn).symm
          _ = ⟪un, B n vn⟫_ℂ := by rw [hBsa]
          _ = ⟪(un : BosonFock), (B n vn : BosonFock)⟫_ℂ := rfl
    change Complex.conjCLE (∑' n : ℕ, ⟪sectorProj n v.1,
      (B n ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ : BosonFock)⟫_ℂ) = _
    rw [Complex.conjCLE.map_tsum, tsum_congr hterm]
  have hpos : (sectorDiagOp B).IsNonnegative := by
    rw [LinearPMap.isNonnegative_iff]
    intro u
    rw [hinner_eq u u]
    obtain ⟨Su, hSu⟩ := exists_finset_sectorProj_eq_zero
      (by rw [← sectorDiagOp_domain B]; exact u.2)
    have hsum_re : Summable (fun n : ℕ ↦ ⟪sectorProj n u.1,
        (B n ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ : BosonFock)⟫_ℂ) :=
      summable_of_ne_finset_zero (s := Su) fun n hn ↦ by
        have hz : (⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ :
            particleSector n) = 0 := Subtype.ext (hSu n hn)
        rw [hz, map_zero, Submodule.coe_zero, inner_zero_right]
    change 0 ≤ Complex.reCLM (∑' n : ℕ, ⟪sectorProj n u.1,
      (B n ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩ : BosonFock)⟫_ℂ)
    rw [Complex.reCLM.map_tsum hsum_re]
    exact tsum_nonneg fun n ↦ hnonneg n ⟨sectorProj n u.1, sectorProj_mem_particleSector n u.1⟩
  have hdense : Dense ((sectorDiagOp B).domain : Set BosonFock) := by
    rw [sectorDiagOp_domain]; exact dense_finiteParticleSpan
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_forall_adjoint_add_self_eq_zero_of_isNonnegative
    hdense hsym hpos]
  intro y hy
  have hproj0 : ∀ n : ℕ, sectorProj n (y : BosonFock) = 0 := fun n ↦ by
    let yn : particleSector n := ⟨sectorProj n y.1, sectorProj_mem_particleSector n y.1⟩
    have h0 : ⟪(yn : BosonFock), ((sectorDiagOp B)† y : BosonFock) + (y : BosonFock)⟫_ℂ = 0 := by
      rw [hy, inner_zero_right]
    have hadj_y : ⟪(yn : BosonFock), ((sectorDiagOp B)† y : BosonFock)⟫_ℂ =
        ⟪(B n yn : BosonFock), (yn : BosonFock)⟫_ℂ := by
      have hadj := LinearPMap.adjoint_isFormalAdjoint hdense y
        ⟨yn.1, by rw [sectorDiagOp_domain]; exact mem_finiteParticleSpan_of_mem_particleSector yn.2⟩
      rw [← inner_conj_symm (yn : BosonFock), hadj,
        sectorDiagOp_apply_of_mem_particleSector B yn, inner_conj_symm]
      exact (inner_eq_inner_sectorProj_of_mem_isa (B n yn).2 y.1).symm
    have hyy : ⟪(yn : BosonFock), (y : BosonFock)⟫_ℂ = ((‖(yn : BosonFock)‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_eq_inner_sectorProj_of_mem_isa yn.2 y.1, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [inner_add_right, hadj_y, hyy] at h0
    have hre := congrArg Complex.re h0
    rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    have hb : 0 ≤ (⟪(B n yn : BosonFock), (yn : BosonFock)⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]; exact hnonneg n yn
    have hnorm0 : ‖(yn : BosonFock)‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖(yn : BosonFock)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hhas : HasSum (fun n : ℕ ↦ sectorProj n (y : BosonFock)) 0 := by
    simpa only [hproj0] using hasSum_zero
  exact (hasSum_sectorProj (y : BosonFock)).unique hhas

private def collectiveInteractionSectorB (s : ℂ) (hs : 1 / 2 < s.re) :
    ∀ n : ℕ, particleSector n →L[ℂ] particleSector n
  | 0 => 0
  | n + 1 => (collectiveCreateSector s hs n).comp (collectiveAnnihilSector s hs n)

/-- Core of $C_s^\dagger C_s$ on `finiteParticleSpan`, assembled from bounded sector
restrictions $C_s^\dagger(n) C_s(n)$ on each $(n + 1)$-particle sector. -/
def collectiveInteractionSectorOp (s : ℂ) (hs : 1 / 2 < s.re) : BosonFock →ₗ.[ℂ] BosonFock :=
  sectorDiagOp (collectiveInteractionSectorB s hs)

@[simp] theorem collectiveInteractionSectorOp_domain (s : ℂ) (hs : 1 / 2 < s.re) :
    (collectiveInteractionSectorOp s hs).domain = finiteParticleSpan := by rfl

theorem collectiveInteractionSectorOp_apply_zero {s : ℂ} (hs : 1 / 2 < s.re)
    (v : particleSector 0) :
    collectiveInteractionSectorOp s hs
        ⟨v.1, (collectiveInteractionSectorOp_domain s hs).symm ▸
          mem_finiteParticleSpan_of_mem_particleSector v.2⟩ = 0 := by
  change sectorDiagOp (collectiveInteractionSectorB s hs)
      ⟨v.1, (sectorDiagOp_domain _).symm ▸
        mem_finiteParticleSpan_of_mem_particleSector v.2⟩ = 0
  rw [sectorDiagOp_apply_of_mem_particleSector]; rfl

theorem collectiveInteractionSectorOp_apply_succ {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ)
    (v : particleSector (n + 1)) :
    collectiveInteractionSectorOp s hs
        ⟨v.1, (collectiveInteractionSectorOp_domain s hs).symm ▸
          mem_finiteParticleSpan_of_mem_particleSector v.2⟩ =
      collectiveCreate s hs
        ⟨(collectiveAnnihil s hs ⟨v.1,
            (collectiveAnnihil_domain s hs).symm ▸ particleSector_le_numberSqrtDomain (n + 1) v.2⟩ :
            BosonFock),
          (collectiveCreate_domain s hs).symm ▸ particleSector_le_numberSqrtDomain n
            (by rw [← coe_collectiveAnnihilSector hs n v]
                exact (collectiveAnnihilSector s hs n v).2)⟩ := by
  have harg : (⟨(collectiveAnnihilSector s hs n v : BosonFock),
      (collectiveCreate_domain s hs).symm ▸ particleSector_le_numberSqrtDomain n
        (collectiveAnnihilSector s hs n v).2⟩ : (collectiveCreate s hs).domain) =
      ⟨(collectiveAnnihil s hs ⟨v.1,
          (collectiveAnnihil_domain s hs).symm ▸ particleSector_le_numberSqrtDomain (n + 1) v.2⟩ :
          BosonFock),
        (collectiveCreate_domain s hs).symm ▸ particleSector_le_numberSqrtDomain n
          (by rw [← coe_collectiveAnnihilSector hs n v]
              exact (collectiveAnnihilSector s hs n v).2)⟩ :=
    Subtype.ext (coe_collectiveAnnihilSector hs n v)
  change sectorDiagOp (collectiveInteractionSectorB s hs)
      ⟨v.1, (sectorDiagOp_domain _).symm ▸
        mem_finiteParticleSpan_of_mem_particleSector v.2⟩ = _
  rw [sectorDiagOp_apply_of_mem_particleSector, collectiveInteractionSectorB,
    ContinuousLinearMap.comp_apply, coe_collectiveCreateSector, harg]

/-- Essential self-adjointness of $C_s^\dagger C_s$ on `finiteParticleSpan` for every
$\mathrm{Re}(s) > 1/2$. -/
theorem isEssentiallySelfAdjoint_collectiveInteractionSectorOp (s : ℂ) (hs : 1 / 2 < s.re) :
    (collectiveInteractionSectorOp s hs).IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_sectorDiagOp (collectiveInteractionSectorB s hs) ?_ ?_
  · intro n; cases n with
    | zero => rw [ContinuousLinearMap.isSelfAdjoint_iff']; exact map_zero _
    | succ n =>
        dsimp only [collectiveInteractionSectorB]
        rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
          collectiveAnnihilSector_adjoint, collectiveCreateSector_adjoint]
  · intro n u; cases n with
    | zero => simp [collectiveInteractionSectorB]
    | succ n =>
        change 0 ≤ RCLike.re ⟪(u : BosonFock),
          (collectiveCreateSector s hs n (collectiveAnnihilSector s hs n u) : BosonFock)⟫_ℂ
        rw [inner_collectiveCreateSector, inner_self_eq_norm_sq_to_K]; norm_cast; exact sq_nonneg _

private def homogDirichletSectorMap (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) (r : ℕ)
    (hK : ∀ k ∈ K, primeOmega k = r) (n : ℕ) :
    particleSector n →L[ℂ] particleSector (n - r) :=
  ∑ k ∈ K.attach, (f k.1 * (k.1 : ℂ) ^ (-s)) • annihilNatSectorSub k.1 r (hK k.1 k.2) n

private def homogDirichletSectorB (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) (r : ℕ)
    (hK : ∀ k ∈ K, primeOmega k = r) (n : ℕ) :
    particleSector n →L[ℂ] particleSector n :=
  (homogDirichletSectorMap f s K r hK n).adjoint.comp (homogDirichletSectorMap f s K r hK n)

/-- Homogeneous-sector finite-support interaction $\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$
on `finiteParticleSpan` when every $k \in K$ satisfies $\Omega(k) = r$. -/
def homogDirichletSectorOp (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) (r : ℕ)
    (hK : ∀ k ∈ K, primeOmega k = r) : BosonFock →ₗ.[ℂ] BosonFock :=
  sectorDiagOp (homogDirichletSectorB f s K r hK)

@[simp] theorem homogDirichletSectorOp_domain (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+) (r : ℕ)
    (hK : ∀ k ∈ K, primeOmega k = r) :
    (homogDirichletSectorOp f s K r hK).domain = finiteParticleSpan := by rfl

theorem homogDirichletSectorOp_apply_particleSector (f : ℕ+ → ℂ) (s : ℂ) (K : Finset ℕ+)
    (r : ℕ) (hK : ∀ k ∈ K, primeOmega k = r) {n : ℕ} (v : particleSector n)
    (hfin : (dirichletRingFinOp f s K
        ⟨v.1, (dirichletRingFinOp_domain f s K).symm ▸ (Submodule.mem_iInf _).mpr fun k ↦
          (Submodule.mem_iInf _).mpr fun _ ↦ particleSector_le_annihilNatDomain k n v.2⟩ :
        BosonFock) ∈ (dirichletRingAdjOp f s K).domain) :
    homogDirichletSectorOp f s K r hK
        ⟨v.1, (homogDirichletSectorOp_domain f s K r hK).symm ▸
          mem_finiteParticleSpan_of_mem_particleSector v.2⟩ =
      dirichletRingAdjOp f s K ⟨(dirichletRingFinOp f s K
        ⟨v.1, (dirichletRingFinOp_domain f s K).symm ▸ (Submodule.mem_iInf _).mpr fun k ↦
          (Submodule.mem_iInf _).mpr fun _ ↦ particleSector_le_annihilNatDomain k n v.2⟩ :
        BosonFock), hfin⟩ := by
  change sectorDiagOp (homogDirichletSectorB f s K r hK)
      ⟨v.1, (sectorDiagOp_domain _).symm ▸
        mem_finiteParticleSpan_of_mem_particleSector v.2⟩ = _
  rw [sectorDiagOp_apply_of_mem_particleSector, homogDirichletSectorB,
    ContinuousLinearMap.comp_apply]
  have hF_eq : (homogDirichletSectorMap f s K r hK n v : BosonFock) =
      dirichletRingFinOp f s K
        ⟨v.1, (dirichletRingFinOp_domain f s K).symm ▸ (Submodule.mem_iInf _).mpr fun k ↦
          (Submodule.mem_iInf _).mpr fun _ ↦ particleSector_le_annihilNatDomain k n v.2⟩ := by
    rw [homogDirichletSectorMap, sum_apply, Submodule.coe_sum,
      dirichletRingFinOp_apply f s K _ fun k _ ↦ particleSector_le_annihilNatDomain k n v.2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, Submodule.coe_smul, coe_annihilNatSectorSub]
  by_cases hle : r ≤ n
  · have hadj : (homogDirichletSectorMap f s K r hK n).adjoint =
        ∑ k ∈ K.attach,
          (star (f k.1) * (k.1 : ℂ) ^ (-star s)) • createNatSectorSub k.1 r (hK k.1 k.2) n := by
      rw [homogDirichletSectorMap, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ, starRingEnd_apply, star_mul, star_pnat_cpow_neg_isa,
        annihilNatSectorSub_adjoint, mul_comm]
    have hfin' : (dirichletRingFinOp f s K ⟨v.1, (dirichletRingFinOp_domain f s K).symm ▸
        (Submodule.mem_iInf _).mpr fun k ↦
          (Submodule.mem_iInf _).mpr fun _ ↦ particleSector_le_annihilNatDomain k n v.2⟩ :
        BosonFock) ∈ ⨅ k ∈ K, createNatDomain k := by
      rw [← dirichletRingAdjOp_domain f s K]; exact hfin
    rw [hadj, sum_apply, Submodule.coe_sum,
      dirichletRingAdjOp_apply f s K hfin fun k hk ↦
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hfin' k) hk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_apply, Submodule.coe_smul, coe_createNatSectorSub_of_le _ _ _ hle]
    congr 2; exact Subtype.ext hF_eq
  · have hzF : homogDirichletSectorMap f s K r hK n v = 0 := by
      rw [homogDirichletSectorMap, sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [smul_apply, Subtype.ext_iff, Submodule.coe_smul, coe_annihilNatSectorSub,
        annihilNat_eq_zero_of_lt_primeOmega ((hK k.1 k.2).symm ▸ (not_le.mp hle)) v.2,
        smul_zero, Submodule.coe_zero]
    have hzF' : (dirichletRingFinOp f s K
        ⟨v.1, (dirichletRingFinOp_domain f s K).symm ▸ (Submodule.mem_iInf _).mpr fun k ↦
          (Submodule.mem_iInf _).mpr fun _ ↦ particleSector_le_annihilNatDomain k n v.2⟩ :
        BosonFock) = 0 := by rw [← hF_eq, hzF, Submodule.coe_zero]
    have hz_arg : (⟨(dirichletRingFinOp f s K
        ⟨v.1, (dirichletRingFinOp_domain f s K).symm ▸ (Submodule.mem_iInf _).mpr fun k ↦
          (Submodule.mem_iInf _).mpr fun _ ↦ particleSector_le_annihilNatDomain k n v.2⟩ :
        BosonFock), hfin⟩ : (dirichletRingAdjOp f s K).domain) = 0 := Subtype.ext hzF'
    rw [hzF, map_zero, Submodule.coe_zero]
    exact ((congrArg (fun x ↦ (dirichletRingAdjOp f s K x : BosonFock)) hz_arg).trans
      (dirichletRingAdjOp f s K).map_zero).symm

/-- Essential self-adjointness of any homogeneous-sector finite-support interaction
$\hat{F}_{s, K}^\dagger \hat{F}_{s, K}$ on `finiteParticleSpan` (`\forall k ∈ K, Ω(k) = r`). -/
theorem isEssentiallySelfAdjoint_homogDirichletSectorOp (f : ℕ+ → ℂ) (s : ℂ)
    (K : Finset ℕ+) (r : ℕ) (hK : ∀ k ∈ K, primeOmega k = r) :
    (homogDirichletSectorOp f s K r hK).IsEssentiallySelfAdjoint := by
  refine isEssentiallySelfAdjoint_sectorDiagOp (homogDirichletSectorB f s K r hK) ?_ ?_
  · intro n
    rw [ContinuousLinearMap.isSelfAdjoint_iff', homogDirichletSectorB,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  · intro n u
    change 0 ≤ RCLike.re ⟪(u : BosonFock),
      ((homogDirichletSectorMap f s K r hK n).adjoint
        (homogDirichletSectorMap f s K r hK n u) : BosonFock)⟫_ℂ
    change 0 ≤ RCLike.re ⟪u, (homogDirichletSectorMap f s K r hK n).adjoint
      (homogDirichletSectorMap f s K r hK n u)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast; exact sq_nonneg _

end Papers.arxiv_2412_05991

end
