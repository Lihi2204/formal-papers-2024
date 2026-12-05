module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Onorati, J. Kitzinger, J. Helsen, M.
   Ioannou, A. H. Werner, I. Roth, J. Eisert, "Noise-mitigated randomized measurements and
   self-calibrating shadow estimation", arXiv:2403.04751 (v1), https://arxiv.org/abs/2403.04751.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04751.Defs

/-!
# CNOT-Dihedral Group Calibration and Self-Calibrating Circuit Shadows (`arXiv:2403.04751v1`)

Formalizes the CNOT-dihedral calibration section (`sec:CNOT-dihedral`,
`RobustShadowPRLFinal.tex:1602-1838`) of E. Onorati, J. Kitzinger, J. Helsen, M. Ioannou,
A. H. Werner, I. Roth, and J. Eisert, *Noise-mitigated randomized measurements and
self-calibrating shadow estimation*, `arXiv:2403.04751v1`:

* Random-sequence twirl identities for gate-independent noise over any finite unitary subgroup.
* **Lemma 2** (`app:RB_dihedral`): exact three-irrep expansion and two-term fitting model for
  CNOT-dihedral randomized benchmarking.
* **Lemma 4** (`lemma:circuit_M_estimator`): exact physical frame operator `ℳ♮_{m+1}` and
  unbiasedness of the calibrated single-shot shadow estimator `ρ̂_{m+1}`.
* **Lemma 3** (`shadow_dihedral_fitting_model`): sharp repair of the fitting model for the
  shadow CNOT-dihedral scheme (`⟨⟨E|Π_adj|ρ⟩⟩ λ_Z(Λ)^{m+1}`), together with a genuine single-qubit
  counterexample to the literal `Π_Z` formula stated at `RobustShadowPRLFinal.tex:1721`.

## Main declarations
* `Papers.arxiv_2403_04751.seqProd`, `Papers.arxiv_2403_04751.noisySeq`: ordered gate products
  and noisy circuit sequences under gate-independent noise.
* `Papers.arxiv_2403_04751.rbSequence_avg_eq_channelTwirl_pow`,
  `Papers.arxiv_2403_04751.rbSequence_avg_dephasing_eq`: subgroup-averaged RB sequence twirl
  identities.
* `Papers.arxiv_2403_04751.cnotDihedralRBSurvival`,
  `Papers.arxiv_2403_04751.lemma_cnotDihedral_rb_exact`,
  `Papers.arxiv_2403_04751.lemma_cnotDihedral_rb_fitting_model`: Lemma 2.
* `Papers.arxiv_2403_04751.circuitPhysicalFrameOp`,
  `Papers.arxiv_2403_04751.lemma_circuit_M_estimator`,
  `Papers.arxiv_2403_04751.calibratedCircuitShadow`,
  `Papers.arxiv_2403_04751.calibratedCircuitShadow_unbiased`: Lemma 4 and shadow unbiasedness.
* `Papers.arxiv_2403_04751.shadowDihedralSurvival`,
  `Papers.arxiv_2403_04751.shadow_dihedral_fitting_model`,
  `Papers.arxiv_2403_04751.shadow_dihedral_fitting_model_literal_counterexample`: Lemma 3 sharp
  repair and single-qubit counterexample to the literal `Π_Z` typo.
-/

public section
noncomputable section

open scoped Matrix
open Matrix

namespace Papers.arxiv_2403_04751

/-! ### 1. Random sequence composition and subgroup RB twirl identities -/

section RandomSequences

/-- Ordered product `k_{m-1} * ... * k_0` of a sequence of `m` matrices. -/
def seqProd {d : Type*} [Fintype d] [DecidableEq d] :
    ∀ {m : ℕ}, (Fin m → Matrix d d ℂ) → Matrix d d ℂ
  | 0, _ => 1
  | m + 1, ks => ks (Fin.last m) * seqProd (fun i : Fin m ↦ ks i.castSucc)

/-- Empty sequence product is `1`. -/
@[simp]
theorem seqProd_zero {d : Type*} [Fintype d] [DecidableEq d] (ks : Fin 0 → Matrix d d ℂ) :
    seqProd ks = 1 := by rfl

/-- Recursive step for `seqProd`. -/
@[simp]
theorem seqProd_succ {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ}
    (ks : Fin (m + 1) → Matrix d d ℂ) :
    seqProd ks = ks (Fin.last m) * seqProd (fun i : Fin m ↦ ks i.castSucc) := by rfl

/-- Noisy circuit sequence `φ(k_{m-1}) ∘ ... ∘ φ(k_0)` with `φ(k) = Λ ∘ Ad(k)`. -/
def noisySeq {d : Type*} [Fintype d] (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    ∀ {m : ℕ}, (Fin m → Matrix d d ℂ) → (Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
  | 0, _ => LinearMap.id
  | m + 1, ks => noisyImpl Λ (ks (Fin.last m)) ∘ₗ noisySeq Λ (fun i : Fin m ↦ ks i.castSucc)

/-- Empty noisy sequence is the identity superoperator. -/
@[simp]
theorem noisySeq_zero {d : Type*} [Fintype d] (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ)
    (ks : Fin 0 → Matrix d d ℂ) :
    noisySeq Λ ks = LinearMap.id := by rfl

/-- Recursive step for `noisySeq`. -/
@[simp]
theorem noisySeq_succ {d : Type*} [Fintype d] (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) {m : ℕ}
    (ks : Fin (m + 1) → Matrix d d ℂ) :
    noisySeq Λ ks =
      noisyImpl Λ (ks (Fin.last m)) ∘ₗ noisySeq Λ (fun i : Fin m ↦ ks i.castSucc) := by rfl

private lemma linearMap_sum_comp {R M N P α : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (s : Finset α) (f : α → (N →ₗ[R] P)) (g : M →ₗ[R] N) :
    (∑ a ∈ s, f a) ∘ₗ g = ∑ a ∈ s, f a ∘ₗ g := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

private lemma linearMap_comp_sum {R M N P α : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P]
    (f : N →ₗ[R] P) (s : Finset α) (g : α → (M →ₗ[R] N)) :
    f ∘ₗ (∑ a ∈ s, g a) = ∑ a ∈ s, f ∘ₗ g a := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

private lemma unitaryChannel_one {d : Type*} [Fintype d] [DecidableEq d] :
    unitaryChannel (1 : Matrix d d ℂ) = LinearMap.id := by
  apply LinearMap.ext; intro X
  simp only [unitaryChannel_apply, Matrix.conjTranspose_one, one_mul, mul_one, LinearMap.id_apply]

private lemma unitaryChannel_mul {d : Type*} [Fintype d] (A B : Matrix d d ℂ) :
    unitaryChannel (A * B) = unitaryChannel A ∘ₗ unitaryChannel B := by
  apply LinearMap.ext; intro X
  simp only [unitaryChannel_apply, LinearMap.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma unitaryChannel_comp_conjTranspose {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℂ} (hP : P ∈ unitaryGroup d ℂ) :
    unitaryChannel P ∘ₗ unitaryChannel Pᴴ = LinearMap.id := by
  rw [← unitaryChannel_mul]
  have h1 : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hP
  rw [h1, unitaryChannel_one]

private lemma channelTwirl_eq_sum_comp {d : Type*} [Fintype d]
    (S : Finset (Matrix d d ℂ)) (Φ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    channelTwirl S Φ =
      (S.card : ℂ)⁻¹ • ∑ U ∈ S, unitaryChannel Uᴴ ∘ₗ Φ ∘ₗ unitaryChannel U := by
  apply LinearMap.ext; intro X
  simp only [channelTwirl_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, unitaryChannel_apply, Matrix.conjTranspose_conjTranspose]

private lemma one_mem_subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite) :
    (1 : Matrix d d ℂ) ∈ subgroupFinset G hG :=
  (mem_subgroupFinset G hG 1).2 ⟨1, G.one_mem, rfl⟩

private lemma mul_mem_subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    {G : Subgroup (unitaryGroup d ℂ)} {hG : (G : Set (unitaryGroup d ℂ)).Finite}
    {A B : Matrix d d ℂ} (hA : A ∈ subgroupFinset G hG) (hB : B ∈ subgroupFinset G hG) :
    A * B ∈ subgroupFinset G hG := by
  rcases (mem_subgroupFinset G hG A).1 hA with ⟨U, hU, rfl⟩
  rcases (mem_subgroupFinset G hG B).1 hB with ⟨V, hV, rfl⟩
  exact (mem_subgroupFinset G hG _).2 ⟨U * V, G.mul_mem hU hV, rfl⟩

private lemma conjTranspose_mem_subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    {G : Subgroup (unitaryGroup d ℂ)} {hG : (G : Set (unitaryGroup d ℂ)).Finite}
    {A : Matrix d d ℂ} (hA : A ∈ subgroupFinset G hG) :
    Aᴴ ∈ subgroupFinset G hG := by
  rcases (mem_subgroupFinset G hG A).1 hA with ⟨U, hU, rfl⟩
  exact (mem_subgroupFinset G hG _).2 ⟨U⁻¹, G.inv_mem hU, coe_unitaryGroup_inv U⟩

private lemma seqProd_mem_subgroupFinset {d : Type*} [Fintype d] [DecidableEq d]
    {G : Subgroup (unitaryGroup d ℂ)} {hG : (G : Set (unitaryGroup d ℂ)).Finite} :
    ∀ {m : ℕ} (ks : Fin m → subgroupFinset G hG),
      seqProd (fun i ↦ (ks i).1) ∈ subgroupFinset G hG
  | 0, _ => one_mem_subgroupFinset G hG
  | m + 1, ks =>
      mul_mem_subgroupFinset (ks (Fin.last m)).2
        (seqProd_mem_subgroupFinset (fun i : Fin m ↦ ks i.castSucc))

private lemma sum_subgroupFinset_mul_right {d α : Type*} [Fintype d] [DecidableEq d]
    [AddCommMonoid α] {G : Subgroup (unitaryGroup d ℂ)}
    {hG : (G : Set (unitaryGroup d ℂ)).Finite} {P : Matrix d d ℂ}
    (hP : P ∈ subgroupFinset G hG) (f : Matrix d d ℂ → α) :
    ∑ U ∈ subgroupFinset G hG, f (U * P) = ∑ V ∈ subgroupFinset G hG, f V := by
  have hPu : P ∈ unitaryGroup d ℂ := mem_unitaryGroup_of_mem_subgroupFinset hP
  have hP1 : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hPu
  have hP2 : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hPu
  refine Finset.sum_nbij (fun U ↦ U * P) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro U hU
    exact mul_mem_subgroupFinset hU hP
  · intro U₁ _ U₂ _ hEq
    have hmul : U₁ * P * Pᴴ = U₂ * P * Pᴴ := congrArg (· * Pᴴ) hEq
    simpa [Matrix.mul_assoc, hP1] using hmul
  · intro V hV
    refine ⟨V * Pᴴ, mul_mem_subgroupFinset hV (conjTranspose_mem_subgroupFinset hP), ?_⟩
    simp [Matrix.mul_assoc, hP2]

private def piFinSuccEquiv {α : Type*} (m : ℕ) :
    ((Fin m → α) × α) ≃ (Fin (m + 1) → α) where
  toFun p i := Fin.lastCases p.2 p.1 i
  invFun f := (fun i : Fin m ↦ f i.castSucc, f (Fin.last m))
  left_inv p := by
    ext i
    · simp
    · simp
  right_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp

private lemma rbSequence_avg_step {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite)
    (Ψ Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (m : ℕ) :
    (((subgroupFinset G hG).card : ℂ) ^ (m + 1))⁻¹ •
      ∑ ks : Fin (m + 1) → subgroupFinset G hG,
        unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ Ψ ∘ₗ
          noisySeq Λ (fun i ↦ (ks i).1) =
      channelTwirl (subgroupFinset G hG) (Ψ ∘ₗ Λ) ∘ₗ
        ((((subgroupFinset G hG).card : ℂ) ^ m)⁻¹ •
          ∑ ks : Fin m → subgroupFinset G hG,
            unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ
              noisySeq Λ (fun i ↦ (ks i).1)) := by
  set S := subgroupFinset G hG
  have hsum :
      ∑ ks : Fin (m + 1) → S,
        unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ Ψ ∘ₗ
          noisySeq Λ (fun i ↦ (ks i).1) =
      ∑ ks_init : Fin m → S, ∑ x : S,
        (unitaryChannel ((x.1 * seqProd (fun i ↦ (ks_init i).1))ᴴ) ∘ₗ (Ψ ∘ₗ Λ) ∘ₗ
          unitaryChannel (x.1 * seqProd (fun i ↦ (ks_init i).1))) ∘ₗ
          (unitaryChannel ((seqProd (fun i ↦ (ks_init i).1))ᴴ) ∘ₗ
            noisySeq Λ (fun i ↦ (ks_init i).1)) := by
    rw [← Equiv.sum_comp (piFinSuccEquiv m), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ks_init _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    set P := seqProd (fun i ↦ (ks_init i).1)
    have hP : P ∈ unitaryGroup d ℂ :=
      mem_unitaryGroup_of_mem_subgroupFinset (seqProd_mem_subgroupFinset ks_init)
    have h1 : (fun i : Fin m ↦ (piFinSuccEquiv m (ks_init, x) i.castSucc).1) =
        fun i : Fin m ↦ (ks_init i).1 := by
      funext i; simp [piFinSuccEquiv]
    have h2 : (piFinSuccEquiv m (ks_init, x) (Fin.last m)).1 = x.1 := by
      simp [piFinSuccEquiv]
    have hPP : unitaryChannel P ∘ₗ unitaryChannel Pᴴ ∘ₗ
        noisySeq Λ (fun i ↦ (ks_init i).1) = noisySeq Λ (fun i ↦ (ks_init i).1) := by
      rw [← LinearMap.comp_assoc, unitaryChannel_comp_conjTranspose hP, LinearMap.id_comp]
    rw [seqProd_succ, noisySeq_succ, h1, h2, noisyImpl_def]
    simp only [unitaryChannel_mul, LinearMap.comp_assoc]
    rw [hPP]
  rw [hsum]
  have hinner : ∀ ks_init : Fin m → S,
      ∑ x : S,
        (unitaryChannel ((x.1 * seqProd (fun i ↦ (ks_init i).1))ᴴ) ∘ₗ (Ψ ∘ₗ Λ) ∘ₗ
          unitaryChannel (x.1 * seqProd (fun i ↦ (ks_init i).1))) ∘ₗ
          (unitaryChannel ((seqProd (fun i ↦ (ks_init i).1))ᴴ) ∘ₗ
            noisySeq Λ (fun i ↦ (ks_init i).1)) =
      (∑ V ∈ S, unitaryChannel Vᴴ ∘ₗ (Ψ ∘ₗ Λ) ∘ₗ unitaryChannel V) ∘ₗ
        (unitaryChannel ((seqProd (fun i ↦ (ks_init i).1))ᴴ) ∘ₗ
          noisySeq Λ (fun i ↦ (ks_init i).1)) := by
    intro ks_init
    rw [← linearMap_sum_comp]
    congr 1
    rw [Finset.sum_coe_sort S (fun U ↦
      unitaryChannel ((U * seqProd (fun i ↦ (ks_init i).1))ᴴ) ∘ₗ (Ψ ∘ₗ Λ) ∘ₗ
        unitaryChannel (U * seqProd (fun i ↦ (ks_init i).1)))]
    exact sum_subgroupFinset_mul_right (seqProd_mem_subgroupFinset ks_init)
      (fun V ↦ unitaryChannel Vᴴ ∘ₗ (Ψ ∘ₗ Λ) ∘ₗ unitaryChannel V)
  simp_rw [hinner]
  rw [← linearMap_comp_sum, channelTwirl_eq_sum_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    smul_smul, pow_succ', mul_inv, mul_comm ((S.card : ℂ)⁻¹)]

/-- **Standard RB sequence twirl identity**: averaging `Ad†(k_m ⋯ k_1) ∘ φ(k_m) ∘ ... ∘ φ(k_1)`
over independent uniformly random gates `k_1, ..., k_m` in a finite unitary subgroup `G` yields
the `m`-th power of the subgroup twirl `(channelTwirl S Λ) ^ m`. -/
theorem rbSequence_avg_eq_channelTwirl_pow {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite)
    (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    ∀ m : ℕ,
      (((subgroupFinset G hG).card : ℂ) ^ m)⁻¹ •
        ∑ ks : Fin m → subgroupFinset G hG,
          unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ
            noisySeq Λ (fun i ↦ (ks i).1) =
        (channelTwirl (subgroupFinset G hG) Λ) ^ m
  | 0 => by
      simp only [pow_zero, inv_one, one_smul, Finset.univ_unique, Finset.sum_singleton,
        seqProd_zero, Matrix.conjTranspose_one, unitaryChannel_one, noisySeq_zero,
        LinearMap.id_comp]
      rfl
  | m + 1 => by
      have hstep := rbSequence_avg_step G hG LinearMap.id Λ m
      simp only [LinearMap.id_comp] at hstep
      rw [hstep, rbSequence_avg_eq_channelTwirl_pow G hG Λ m, pow_succ']
      rfl

/-- **Post-processed RB sequence twirl identity** for length `m + 1`: inserting any superoperator
`Ψ` before the final inversion `Ad†(k_{m+1} ⋯ k_1)` yields
`channelTwirl S (Ψ ∘ₗ Λ) ∘ₗ (channelTwirl S Λ) ^ m`. -/
theorem rbSequence_avg_post_eq_channelTwirl_comp_pow {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite)
    (Ψ Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) (m : ℕ) :
    (((subgroupFinset G hG).card : ℂ) ^ (m + 1))⁻¹ •
      ∑ ks : Fin (m + 1) → subgroupFinset G hG,
        unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ Ψ ∘ₗ
          noisySeq Λ (fun i ↦ (ks i).1) =
      channelTwirl (subgroupFinset G hG) (Ψ ∘ₗ Λ) ∘ₗ
        (channelTwirl (subgroupFinset G hG) Λ) ^ m := by
  rw [rbSequence_avg_step, rbSequence_avg_eq_channelTwirl_pow]

/-- **Final-dephasing RB sequence twirl identity** for `m ≥ 1`: averaging
`Ad†(k_m ⋯ k_1) ∘ B ∘ φ(k_m) ∘ ... ∘ φ(k_1)` yields
`channelTwirl S (B ∘ₗ Λ) ∘ₗ (channelTwirl S Λ) ^ (m - 1)`. -/
theorem rbSequence_avg_dephasing_eq {d : Type*} [Fintype d] [DecidableEq d]
    (G : Subgroup (unitaryGroup d ℂ)) (hG : (G : Set (unitaryGroup d ℂ)).Finite)
    (Λ : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (((subgroupFinset G hG).card : ℂ) ^ m)⁻¹ •
      ∑ ks : Fin m → subgroupFinset G hG,
        unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ computationalDephasing d ∘ₗ
          noisySeq Λ (fun i ↦ (ks i).1) =
      channelTwirl (subgroupFinset G hG) (computationalDephasing d ∘ₗ Λ) ∘ₗ
        (channelTwirl (subgroupFinset G hG) Λ) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using rbSequence_avg_post_eq_channelTwirl_comp_pow G hG (computationalDephasing d) Λ k

end RandomSequences

/-! ### 2. Lemma 2: Fitting model for CNOT-dihedral randomized benchmarking -/

section CNOTDihedral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma channelTwirl_cnotDihedralFinset_eq_lambdas [Nonempty ι] (Λ : SuperOp ι) :
    channelTwirl (cnotDihedralFinset ι) Λ =
      lambdaTriv Λ • trivProj (ι → ZMod 2) +
      lambdaZ Λ • pauliZProj (ι → ZMod 2) +
      lambdaOrt Λ • cnotDihedralOrtProj (ι → ZMod 2) := by
  rw [channelTwirl_cnotDihedralFinset, lambdaTriv_def, lambdaZ_def, lambdaOrt_def]

private lemma channelTwirl_cnotDihedralFinset_pow [Nonempty ι] (Λ : SuperOp ι) :
    ∀ m : ℕ,
      (channelTwirl (cnotDihedralFinset ι) Λ) ^ m =
        (lambdaTriv Λ) ^ m • trivProj (ι → ZMod 2) +
        (lambdaZ Λ) ^ m • pauliZProj (ι → ZMod 2) +
        (lambdaOrt Λ) ^ m • cnotDihedralOrtProj (ι → ZMod 2)
  | 0 => by
      simp only [pow_zero, one_smul, trivProj_add_pauliZProj_add_cnotDihedralOrtProj]
      rfl
  | m + 1 => by
      rw [pow_succ', channelTwirl_cnotDihedralFinset_pow Λ m,
        channelTwirl_cnotDihedralFinset_eq_lambdas Λ]
      change (_ ∘ₗ _) = _
      simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
        trivProj_comp_trivProj, trivProj_comp_pauliZProj, trivProj_comp_cnotDihedralOrtProj,
        pauliZProj_comp_trivProj, pauliZProj_comp_pauliZProj, pauliZProj_comp_cnotDihedralOrtProj,
        cnotDihedralOrtProj_comp_trivProj, cnotDihedralOrtProj_comp_pauliZProj,
        cnotDihedralOrtProj_comp_cnotDihedralOrtProj,
        smul_zero, add_zero, zero_add, smul_smul, ← pow_succ]

/-- Expected survival probability `𝒬_avg(m)` for CNOT-dihedral randomized benchmarking
(`RobustShadowPRLFinal.tex:1640`):
`𝔼_{k_1,...,k_m ∈ 𝕂} ⟨⟨Ẽ | φ(k_inv) φ(k_m) ⋯ φ(k_1) | ρ̃₀⟩⟩`. -/
def cnotDihedralRBSurvival (m : ℕ) (Λ : SuperOp ι)
    (E ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℂ :=
  (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ *
    ∑ ks : Fin m → cnotDihedralFinset ι,
      hsInner E ((noisyImpl Λ (seqProd (fun i ↦ (ks i).1))ᴴ ∘ₗ
        noisySeq Λ (fun i ↦ (ks i).1)) ρ₀)

/-- Definitional expansion of `cnotDihedralRBSurvival`. -/
theorem cnotDihedralRBSurvival_def (m : ℕ) (Λ : SuperOp ι)
    (E ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    cnotDihedralRBSurvival m Λ E ρ₀ =
      (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ *
        ∑ ks : Fin m → cnotDihedralFinset ι,
          hsInner E ((noisyImpl Λ (seqProd (fun i ↦ (ks i).1))ᴴ ∘ₗ
            noisySeq Λ (fun i ↦ (ks i).1)) ρ₀) := by rfl

/-- **Lemma 2 (exact 3-irrep expansion)** (`RobustShadowPRLFinal.tex:1645`):
for any superoperator `Λ`,
`𝒬_avg(m) = ⟨⟨E|Λ Π_triv|ρ₀⟩⟩ λ_triv(Λ)^m + ⟨⟨E|Λ Π_Z|ρ₀⟩⟩ λ_Z(Λ)^m`
`+ ⟨⟨E|Λ Π_ort|ρ₀⟩⟩ λ_ort(Λ)^m`. -/
theorem lemma_cnotDihedral_rb_exact [Nonempty ι] (m : ℕ) (Λ : SuperOp ι)
    (E ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    cnotDihedralRBSurvival m Λ E ρ₀ =
      hsInner E (Λ (trivProj (ι → ZMod 2) ρ₀)) * (lambdaTriv Λ) ^ m +
      hsInner E (Λ (pauliZProj (ι → ZMod 2) ρ₀)) * (lambdaZ Λ) ^ m +
      hsInner E (Λ (cnotDihedralOrtProj (ι → ZMod 2) ρ₀)) * (lambdaOrt Λ) ^ m := by
  have htwirl :
      (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ •
        ∑ ks : Fin m → cnotDihedralFinset ι,
          unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ
            noisySeq Λ (fun i ↦ (ks i).1) =
      (channelTwirl (cnotDihedralFinset ι) Λ) ^ m := by
    rw [cnotDihedralFinset_def]
    exact rbSequence_avg_eq_channelTwirl_pow (cnotDihedralGroup ι) cnotDihedralGroup_finite Λ m
  have hlin :
      cnotDihedralRBSurvival m Λ E ρ₀ =
        hsInner E (Λ (((channelTwirl (cnotDihedralFinset ι) Λ) ^ m) ρ₀)) := by
    rw [← htwirl, cnotDihedralRBSurvival_def]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum,
      hsInner_smul_right, hsInner_sum_right, noisyImpl_def]
  rw [hlin, channelTwirl_cnotDihedralFinset_pow]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    hsInner_add_right, hsInner_smul_right]
  ring

/-- **Lemma 2 (two-term fitting model)** (`RobustShadowPRLFinal.tex:1632-1657`):
when `Λ` is trace-preserving and `Π_ort(ρ₀) = 0`, the CNOT-dihedral RB survival probability
satisfies `𝒬_avg(m) = ⟨⟨E|Λ Π_Z|ρ₀⟩⟩ λ_Z(Λ)^m + ⟨⟨E|Λ Π_triv|ρ₀⟩⟩`. -/
theorem lemma_cnotDihedral_rb_fitting_model [Nonempty ι] (m : ℕ) {Λ : SuperOp ι}
    (hΛ : IsTracePreservingMap Λ) (E : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ)
    {ρ₀ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ}
    (hρ₀ : cnotDihedralOrtProj (ι → ZMod 2) ρ₀ = 0) :
    cnotDihedralRBSurvival m Λ E ρ₀ =
      hsInner E (Λ (pauliZProj (ι → ZMod 2) ρ₀)) * (lambdaZ Λ) ^ m +
      hsInner E (Λ (trivProj (ι → ZMod 2) ρ₀)) := by
  have h0 : hsInner E 0 = 0 := by rw [hsInner_def, Matrix.mul_zero, Matrix.trace_zero]
  rw [lemma_cnotDihedral_rb_exact, lambdaTriv_of_tp hΛ, hρ₀, map_zero, h0, one_pow, mul_one,
    zero_mul, add_zero, add_comm]

omit [DecidableEq ι] in
/-- The computational basis state `|0⟩⟨0|^{⊗n}` lies in the kernel of `Π_ort`
(`RobustShadowPRLFinal.tex:1628`). -/
theorem cnotDihedralOrtProj_single_zero :
    cnotDihedralOrtProj (ι → ZMod 2) (Matrix.single (0 : ι → ZMod 2) 0 (1 : ℂ)) = 0 := by
  ext i j
  simp only [cnotDihedralOrtProj_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diag_apply,
    Matrix.single, Matrix.of_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, sub_zero, ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)

/-! ### 3. Lemma 4: Estimated frame operator and unbiasedness for circuit shadows -/

/-- Physical frame operator `ℳ♮_{m+1}` for random circuits consisting of one Clifford gate `c`
followed by `m` CNOT-dihedral gates `k_1, ..., k_m` (`RobustShadowPRLFinal.tex:1781`):
`ℳ♮_{m+1} = 𝔼_{c ∈ 𝒞, k_1,...,k_m ∈ 𝕂} Ad†(k_m ⋯ k_1 c) ∘ B ∘ φ(k_m) ⋯ φ(k_1) φ(c)`. -/
def circuitPhysicalFrameOp (m : ℕ) (Λ : SuperOp ι) : SuperOp ι :=
  ((cliffordFinset ι).card : ℂ)⁻¹ •
    (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ •
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
      unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
        computationalDephasing (ι → ZMod 2) ∘ₗ
        noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
        noisyImpl Λ c

/-- Definitional expansion of `circuitPhysicalFrameOp`. -/
theorem circuitPhysicalFrameOp_def (m : ℕ) (Λ : SuperOp ι) :
    circuitPhysicalFrameOp m Λ =
      ((cliffordFinset ι).card : ℂ)⁻¹ •
        (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ •
        ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
          unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
            computationalDephasing (ι → ZMod 2) ∘ₗ
            noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
            noisyImpl Λ c := by rfl

private lemma channelTwirl_cnotDihedral_dephasing_comp [Nonempty ι] (Λ : SuperOp ι) :
    channelTwirl (cnotDihedralFinset ι) (computationalDephasing (ι → ZMod 2) ∘ₗ Λ) =
      lambdaTriv Λ • trivProj (ι → ZMod 2) + lambdaZ Λ • pauliZProj (ι → ZMod 2) := by
  rw [channelTwirl_cnotDihedralFinset_eq_lambdas]
  have h1 : lambdaTriv (computationalDephasing (ι → ZMod 2) ∘ₗ Λ) = lambdaTriv Λ := by
    rw [lambdaTriv_def, lambdaTriv_def, ← LinearMap.comp_assoc,
      computationalDephasing_eq_trivProj_add_pauliZProj, LinearMap.comp_add,
      trivProj_comp_trivProj, trivProj_comp_pauliZProj, add_zero]
  have h2 : lambdaZ (computationalDephasing (ι → ZMod 2) ∘ₗ Λ) = lambdaZ Λ := by
    rw [lambdaZ_def, lambdaZ_def, ← LinearMap.comp_assoc,
      computationalDephasing_eq_trivProj_add_pauliZProj, LinearMap.comp_add,
      pauliZProj_comp_trivProj, pauliZProj_comp_pauliZProj, zero_add]
  have h3 : lambdaOrt (computationalDephasing (ι → ZMod 2) ∘ₗ Λ) = 0 := by
    rw [lambdaOrt_def, ← LinearMap.comp_assoc,
      computationalDephasing_eq_trivProj_add_pauliZProj, LinearMap.comp_add,
      cnotDihedralOrtProj_comp_trivProj, cnotDihedralOrtProj_comp_pauliZProj, add_zero,
      LinearMap.zero_comp, show superopTrace (0 : SuperOp ι) = 0 by
        rw [superopTrace_def, map_zero], zero_div]
  rw [h1, h2, h3, zero_smul, add_zero]

omit [DecidableEq ι] in
private lemma two_pow_card_add_one_ne_zero' : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := by
  have h : (0 : ℕ) < 2 ^ Fintype.card ι + 1 := Nat.succ_pos _
  exact_mod_cast h.ne'

omit [DecidableEq ι] in
private lemma two_pow_card_sub_one_ne_zero' [Nonempty ι] :
    ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have h2 : 2 ≤ 2 ^ Fintype.card ι := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Fintype.card ι := Nat.pow_le_pow_right (by omega) h1
  intro h0
  have heq : (2 ^ Fintype.card ι : ℕ) = 1 :=
    Nat.cast_injective (by simpa [sub_eq_zero] using h0 :
      ((2 ^ Fintype.card ι : ℕ) : ℂ) = (1 : ℕ))
  omega

/-- **Lemma 4** (`lemma:circuit_M_estimator`, `RobustShadowPRLFinal.tex:1727-1800`):
for any trace-preserving noise channel `Λ` and any circuit depth parameter `m : ℕ`,
the physical frame operator of the self-calibrating circuit shadow protocol satisfies
`ℳ♮_{m+1} = Π_triv + (λ_Z(Λ)^{m+1} / (d + 1)) Π_adj = calibratedFrameOp (λ_Z(Λ)^{m+1})`. -/
theorem lemma_circuit_M_estimator [Nonempty ι] (m : ℕ) {Λ : SuperOp ι}
    (hΛ : IsTracePreservingMap Λ) :
    circuitPhysicalFrameOp m Λ = calibratedFrameOp (ι := ι) ((lambdaZ Λ) ^ (m + 1)) := by
  cases m with
  | zero =>
      have h0 : circuitPhysicalFrameOp 0 Λ = physicalFrameOp (cliffordFinset ι) Λ := by
        rw [circuitPhysicalFrameOp_def, physicalFrameOp_eq_channelTwirl, channelTwirl_eq_sum_comp]
        simp only [pow_zero, inv_one, one_smul, Finset.univ_unique, Finset.sum_singleton,
          seqProd_zero, one_mul, noisySeq_zero, LinearMap.id_comp, noisyImpl_def,
          LinearMap.comp_assoc]
      rw [h0, physicalFrameOp_clifford hΛ, pow_one]
  | succ k =>
      have hinner :
          (((cnotDihedralFinset ι).card : ℂ) ^ (k + 1))⁻¹ •
            ∑ ks : Fin (k + 1) → cnotDihedralFinset ι,
              unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ
                computationalDephasing (ι → ZMod 2) ∘ₗ
                noisySeq Λ (fun i ↦ (ks i).1) =
          trivProj (ι → ZMod 2) + (lambdaZ Λ) ^ (k + 1) • pauliZProj (ι → ZMod 2) := by
        have hseq :=
          rbSequence_avg_post_eq_channelTwirl_comp_pow (cnotDihedralGroup ι)
            cnotDihedralGroup_finite (computationalDephasing (ι → ZMod 2)) Λ k
        rw [← cnotDihedralFinset_def] at hseq
        rw [hseq, channelTwirl_cnotDihedral_dephasing_comp, channelTwirl_cnotDihedralFinset_pow,
          lambdaTriv_of_tp hΛ]
        simp only [one_pow, one_smul, LinearMap.add_comp, LinearMap.comp_add,
          LinearMap.smul_comp, LinearMap.comp_smul,
          trivProj_comp_trivProj, trivProj_comp_pauliZProj, trivProj_comp_cnotDihedralOrtProj,
          pauliZProj_comp_trivProj, pauliZProj_comp_pauliZProj,
          pauliZProj_comp_cnotDihedralOrtProj, smul_zero, add_zero, zero_add, smul_smul,
          ← pow_succ]
      have hcirc :
          circuitPhysicalFrameOp (k + 1) Λ =
            channelTwirl (cliffordFinset ι)
              ((trivProj (ι → ZMod 2) + (lambdaZ Λ) ^ (k + 1) • pauliZProj (ι → ZMod 2)) ∘ₗ Λ) := by
        rw [circuitPhysicalFrameOp_def, channelTwirl_eq_sum_comp]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hfac :
            (((cnotDihedralFinset ι).card : ℂ) ^ (k + 1))⁻¹ •
              ∑ ks : Fin (k + 1) → cnotDihedralFinset ι,
                unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
                  computationalDephasing (ι → ZMod 2) ∘ₗ
                  noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
                  noisyImpl Λ c =
            unitaryChannel cᴴ ∘ₗ
              ((((cnotDihedralFinset ι).card : ℂ) ^ (k + 1))⁻¹ •
                ∑ ks : Fin (k + 1) → cnotDihedralFinset ι,
                  unitaryChannel ((seqProd (fun i ↦ (ks i).1))ᴴ) ∘ₗ
                    computationalDephasing (ι → ZMod 2) ∘ₗ
                    noisySeq Λ (fun i ↦ (ks i).1)) ∘ₗ
              (Λ ∘ₗ unitaryChannel c) := by
          rw [LinearMap.smul_comp, LinearMap.comp_smul, linearMap_sum_comp, linearMap_comp_sum]
          congr 1
          refine Finset.sum_congr rfl fun ks _ ↦ ?_
          rw [Matrix.conjTranspose_mul, unitaryChannel_mul, noisyImpl_def]
          simp only [LinearMap.comp_assoc]
        rw [hfac, hinner]
        simp only [LinearMap.comp_assoc]
      rw [hcirc, channelTwirl_cliffordFinset, calibratedFrameOp_def]
      have htriv :
          superopTrace (trivProj (ι → ZMod 2) ∘ₗ
            (trivProj (ι → ZMod 2) + (lambdaZ Λ) ^ (k + 1) • pauliZProj (ι → ZMod 2)) ∘ₗ Λ) =
              1 := by
        rw [← LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.comp_smul,
          trivProj_comp_trivProj, trivProj_comp_pauliZProj, smul_zero, add_zero]
        exact superopTrace_trivProj_comp_of_tp hΛ
      have hadj :
          superopTrace (adjProj (ι → ZMod 2) ∘ₗ
            (trivProj (ι → ZMod 2) + (lambdaZ Λ) ^ (k + 1) • pauliZProj (ι → ZMod 2)) ∘ₗ Λ) /
              superopTrace (adjProj (ι → ZMod 2)) =
            (lambdaZ Λ) ^ (k + 1 + 1) / (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) := by
        rw [← LinearMap.comp_assoc, LinearMap.comp_add, LinearMap.comp_smul,
          adjProj_comp_trivProj, adjProj_comp_pauliZProj, zero_add, LinearMap.smul_comp,
          superopTrace_smul, superopTrace_adjProj, Fintype.card_fun, ZMod.card]
        have hZ : superopTrace (pauliZProj (ι → ZMod 2) ∘ₗ Λ) =
            lambdaZ Λ * (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) := by
          rw [lambdaZ_eq_div_d_sub_one, div_mul_cancel₀ _ two_pow_card_sub_one_ne_zero']
        rw [hZ]
        have hsub : ((2 ^ Fintype.card ι : ℕ) : ℂ) - 1 ≠ 0 := two_pow_card_sub_one_ne_zero'
        have hadd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero'
        rw [show ((2 ^ Fintype.card ι : ℕ) : ℂ) ^ 2 - 1 =
            (((2 ^ Fintype.card ι : ℕ) : ℂ) - 1) * (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) by ring]
        field_simp
        ring
      rw [htriv, one_smul, hadj]

/-- Single-shot calibrated circuit shadow estimator (`RobustShadowPRLFinal.tex:1729`):
`ρ̂_{m+1}(g_end, b) = ℳ̂_{m+1}⁻¹ (Ad†(g_end)(|b⟩⟨b|))`. -/
def calibratedCircuitShadow (m : ℕ) (Λ : SuperOp ι)
    (g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (b : ι → ZMod 2) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  calibratedFrameOpInv (ι := ι) ((lambdaZ Λ) ^ (m + 1))
    (unitaryChannel g_endᴴ (Matrix.single b b 1))

/-- Definitional expansion of `calibratedCircuitShadow`. -/
theorem calibratedCircuitShadow_def (m : ℕ) (Λ : SuperOp ι)
    (g_end : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) (b : ι → ZMod 2) :
    calibratedCircuitShadow m Λ g_end b =
      calibratedFrameOpInv (ι := ι) ((lambdaZ Λ) ^ (m + 1))
        (unitaryChannel g_endᴴ (Matrix.single b b 1)) := by rfl

private lemma sum_diag_smul_single {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) :
    ∑ b : d, X b b • Matrix.single b b (1 : ℂ) = computationalDephasing d X := by
  ext i j
  rw [computationalDephasing_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp [Finset.sum_ite_eq']
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : ¬(b = i ∧ b = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [hne]

/-- **Unbiasedness of calibrated circuit shadows** (`lemma:circuit_M_estimator`):
when `Λ` is trace-preserving and `λ_Z(Λ) ≠ 0`, the expectation of the single-shot calibrated
circuit shadow `ρ̂_{m+1}` over random `c ∈ 𝒞`, `k_1, ..., k_m ∈ 𝕂`, and computational-basis
outcome `b` weighted by the Born-rule probability `⟨b|φ(k_m)⋯φ(k_1)φ(c)(ρ)|b⟩` equals `ρ`. -/
theorem calibratedCircuitShadow_unbiased [Nonempty ι] (m : ℕ) {Λ : SuperOp ι}
    (hΛ : IsTracePreservingMap Λ) (hZ : lambdaZ Λ ≠ 0)
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    ((cliffordFinset ι).card : ℂ)⁻¹ •
      (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ •
      ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
        ∑ b : ι → ZMod 2,
          ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ b b) •
            calibratedCircuitShadow m Λ (seqProd (fun i ↦ (ks i).1) * c) b = ρ := by
  have hterm : ∀ c ∈ cliffordFinset ι, ∀ ks : Fin m → cnotDihedralFinset ι,
      ∑ b : ι → ZMod 2,
        ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ b b) •
          calibratedCircuitShadow m Λ (seqProd (fun i ↦ (ks i).1) * c) b =
      calibratedFrameOpInv (ι := ι) ((lambdaZ Λ) ^ (m + 1))
        ((unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
          computationalDephasing (ι → ZMod 2) ∘ₗ
          noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
          noisyImpl Λ c) ρ) := by
    intro c _ ks
    simp only [calibratedCircuitShadow_def, ← map_smul, ← map_sum]
    rw [sum_diag_smul_single]
    rfl
  calc
    ((cliffordFinset ι).card : ℂ)⁻¹ •
        (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ •
        ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
          ∑ b : ι → ZMod 2,
            ((noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ noisyImpl Λ c) ρ b b) •
              calibratedCircuitShadow m Λ (seqProd (fun i ↦ (ks i).1) * c) b
      = ((cliffordFinset ι).card : ℂ)⁻¹ •
          (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ •
          ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
            calibratedFrameOpInv (ι := ι) ((lambdaZ Λ) ^ (m + 1))
              ((unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
                computationalDephasing (ι → ZMod 2) ∘ₗ
                noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
                noisyImpl Λ c) ρ) := by
          congr 2
          refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun ks _ ↦ hterm c hc ks
    _ = (calibratedFrameOpInv (ι := ι) ((lambdaZ Λ) ^ (m + 1)) ∘ₗ
          circuitPhysicalFrameOp m Λ) ρ := by
          rw [LinearMap.comp_apply, circuitPhysicalFrameOp_def]
          simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    _ = ρ := by
          rw [lemma_circuit_M_estimator m hΛ,
            calibratedFrameOpInv_comp_calibratedFrameOp (pow_ne_zero _ hZ), LinearMap.id_apply]

/-! ### 4. Lemma 3: Fitting model for shadow CNOT-dihedral scheme and literal counterexample -/

/-- Expected filtered survival signal `𝒬_avg(m + 1)` of the self-calibrating shadow CNOT-dihedral
scheme (`RobustShadowPRLFinal.tex:1745`):
`(d + 1) 𝔼_{c ∈ 𝒞, k_1,...,k_m ∈ 𝕂} ⟨⟨E | Π_adj Ad†(k_m ⋯ k_1 c) B φ(k_m) ⋯ φ(k_1) φ(c) | ρ⟩⟩`. -/
def shadowDihedralSurvival (m : ℕ) (Λ : SuperOp ι)
    (E ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : ℂ :=
  (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
    ((cliffordFinset ι).card : ℂ)⁻¹ *
    (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ *
    ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
      hsInner E (adjProj (ι → ZMod 2)
        ((unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
          computationalDephasing (ι → ZMod 2) ∘ₗ
          noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
          noisyImpl Λ c) ρ))

/-- Definitional expansion of `shadowDihedralSurvival`. -/
theorem shadowDihedralSurvival_def (m : ℕ) (Λ : SuperOp ι)
    (E ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    shadowDihedralSurvival m Λ E ρ =
      (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
        ((cliffordFinset ι).card : ℂ)⁻¹ *
        (((cnotDihedralFinset ι).card : ℂ) ^ m)⁻¹ *
        ∑ c ∈ cliffordFinset ι, ∑ ks : Fin m → cnotDihedralFinset ι,
          hsInner E (adjProj (ι → ZMod 2)
            ((unitaryChannel ((seqProd (fun i ↦ (ks i).1) * c)ᴴ) ∘ₗ
              computationalDephasing (ι → ZMod 2) ∘ₗ
              noisySeq Λ (fun i ↦ (ks i).1) ∘ₗ
              noisyImpl Λ c) ρ)) := by rfl

/-- **Lemma 3 (sharp repair)** (`shadow_dihedral_fitting_model`, matching the proof conclusion at
`RobustShadowPRLFinal.tex:1767` and eq. (14) at `RobustShadowPRLFinal.tex:344`):
for any trace-preserving noise channel `Λ` and any `m : ℕ`,
`𝒬_avg(m + 1) = ⟨⟨E | Π_adj | ρ⟩⟩ λ_Z(Λ)^{m+1}`. -/
theorem shadow_dihedral_fitting_model [Nonempty ι] (m : ℕ) {Λ : SuperOp ι}
    (hΛ : IsTracePreservingMap Λ) (E ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    shadowDihedralSurvival m Λ E ρ =
      hsInner E (adjProj (ι → ZMod 2) ρ) * (lambdaZ Λ) ^ (m + 1) := by
  have hlin :
      shadowDihedralSurvival m Λ E ρ =
        (((2 ^ Fintype.card ι : ℕ) : ℂ) + 1) *
          hsInner E ((adjProj (ι → ZMod 2) ∘ₗ circuitPhysicalFrameOp m Λ) ρ) := by
    rw [shadowDihedralSurvival_def, LinearMap.comp_apply, circuitPhysicalFrameOp_def]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
      hsInner_smul_right, hsInner_sum_right]
    ring
  rw [hlin, lemma_circuit_M_estimator m hΛ, calibratedFrameOp_def]
  simp only [LinearMap.comp_add, LinearMap.comp_smul, adjProj_comp_trivProj, adjProj_comp_adjProj,
    zero_add, LinearMap.smul_apply, hsInner_smul_right]
  have hadd : ((2 ^ Fintype.card ι : ℕ) : ℂ) + 1 ≠ 0 := two_pow_card_add_one_ne_zero'
  field_simp

private def plusState : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹

open scoped ComplexOrder in
private lemma plusState_posSemidef : plusState.PosSemidef := by
  have hone : (Matrix.vecMulVec (fun _ : Fin 1 → ZMod 2 ↦ (1 : ℂ))
      (star fun _ : Fin 1 → ZMod 2 ↦ (1 : ℂ))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star _
  have heq : plusState = (2⁻¹ : ℝ) • Matrix.vecMulVec (fun _ : Fin 1 → ZMod 2 ↦ (1 : ℂ))
      (star fun _ : Fin 1 → ZMod 2 ↦ (1 : ℂ)) := by
    ext i j
    simp [plusState, Matrix.vecMulVec_apply, Complex.real_smul]
  rw [heq]
  exact hone.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)

open scoped ComplexOrder in
private lemma one_sub_plusState_posSemidef : (1 - plusState).PosSemidef := by
  let v : (Fin 1 → ZMod 2) → ℂ := fun x ↦ (-1 : ℂ) ^ (x 0).val
  have hv : (Matrix.vecMulVec v (star v)).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star v
  have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦
    match a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
  have heq : 1 - plusState = (2⁻¹ : ℝ) • Matrix.vecMulVec v (star v) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, plusState, Matrix.of_apply,
      Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat,
      Matrix.vecMulVec_apply, Pi.star_apply, v, star_pow, star_neg, star_one]
    have hi := hz (i 0)
    have hj := hz (j 0)
    by_cases hij : i = j
    · subst hij
      rcases hi with h | h <;> simp [h, ZMod.val_one] <;> norm_num
    · have hne : i 0 ≠ j 0 := fun h ↦ hij (funext fun k ↦ by fin_cases k; exact h)
      rcases hi with h1 | h1 <;> rcases hj with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · simp [hij, h1, h2, ZMod.val_one]
      · simp [hij, h1, h2, ZMod.val_one]
      · exact absurd (h1.trans h2.symm) hne
  rw [heq]
  exact hv.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)

private lemma plusState_trace : plusState.trace = 1 := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, plusState, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

private lemma plusState_isDensityMatrix : plusState.IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.2 ⟨plusState_posSemidef, plusState_trace⟩

private lemma plusState_isEffect : plusState.IsEffect :=
  Matrix.isEffect_iff.2 ⟨plusState_posSemidef, one_sub_plusState_posSemidef⟩

private lemma pauliZProj_plusState : pauliZProj (Fin 1 → ZMod 2) plusState = 0 := by
  ext i j
  rw [pauliZProj_apply, plusState_trace]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one,
    Nat.cast_ofNat, Matrix.zero_apply, plusState, Matrix.of_apply]
  by_cases hij : i = j <;> simp [hij]

private lemma hsInner_plusState_adjProj :
    hsInner plusState (adjProj (Fin 1 → ZMod 2) plusState) = (2 : ℂ)⁻¹ := by
  have hmul : plusStateᴴ * plusState = plusState := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, plusState, Matrix.of_apply, star_inv₀, star_ofNat,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one,
      nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
  have hconj : plusStateᴴ = plusState := by
    ext i j
    simp [plusState]
  rw [hsInner_def, adjProj_apply, plusState_trace, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    pow_one, Nat.cast_ofNat, Matrix.mul_sub, hmul, Matrix.mul_smul, Matrix.mul_one, hconj,
    Matrix.trace_sub, Matrix.trace_smul, plusState_trace, smul_eq_mul]
  norm_num

/-- **Counterexample to the literal `Π_Z` formula in Lemma 3**
(`RobustShadowPRLFinal.tex:1721`): on a single qubit (`Fin 1`) under the noiseless identity
channel `Λ = id`, with genuine pure state `ρ = |+⟩⟨+|` and rank-1 POVM effect `E = |+⟩⟨+|`,
for every `m : ℕ` the true expectation is `𝒬_avg(m + 1) = 1/2`, whereas
`⟨⟨E|Π_Z|ρ⟩⟩ λ_Z(Λ)^{m+1} = 0`. -/
theorem shadow_dihedral_fitting_model_literal_counterexample :
    ∃ (Λ : SuperOp (Fin 1)) (E ρ : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ),
      IsQuantumChannel Λ ∧ E.IsEffect ∧ ρ.IsDensityMatrix ∧
        ∀ m : ℕ,
          shadowDihedralSurvival m Λ E ρ = (2 : ℂ)⁻¹ ∧
          hsInner E (pauliZProj (Fin 1 → ZMod 2) ρ) * (lambdaZ Λ) ^ (m + 1) = 0 ∧
          shadowDihedralSurvival m Λ E ρ ≠
            hsInner E (pauliZProj (Fin 1 → ZMod 2) ρ) * (lambdaZ Λ) ^ (m + 1) := by
  refine ⟨LinearMap.id, plusState, plusState, IsQuantumChannel.id, plusState_isEffect,
    plusState_isDensityMatrix, fun m ↦ ?_⟩
  have hZ : lambdaZ (LinearMap.id : SuperOp (Fin 1)) = 1 := nonvacuity_defs_id.2.1
  have hsurv : shadowDihedralSurvival m LinearMap.id plusState plusState = (2 : ℂ)⁻¹ := by
    rw [shadow_dihedral_fitting_model m IsQuantumChannel.id.isTracePreservingMap,
      hsInner_plusState_adjProj, hZ, one_pow, mul_one]
  have hlit :
      hsInner plusState (pauliZProj (Fin 1 → ZMod 2) plusState) *
        (lambdaZ (LinearMap.id : SuperOp (Fin 1))) ^ (m + 1) = 0 := by
    rw [pauliZProj_plusState, hsInner_def, Matrix.mul_zero, Matrix.trace_zero, zero_mul]
  refine ⟨hsurv, hlit, ?_⟩
  rw [hsurv, hlit]
  norm_num

end CNOTDihedral

end Papers.arxiv_2403_04751
