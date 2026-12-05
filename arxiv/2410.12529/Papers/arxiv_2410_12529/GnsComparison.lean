module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v1),
   https://arxiv.org/abs/2410.12529v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12529.GhzCohomology
public import Papers.arxiv_2410_12529.HodgeInnerProduct

/-!
# GNS Right-Restriction Comparison and Non-Symmetry of the GNS Poincaré Polynomial

This module formalizes the comparison between the two-sided support-sandwich restriction
$\mathcal{O}|_{\rho} = s_\rho \mathcal{O} s_\rho$ and the GNS right-restriction
$\mathcal{O}\|_{\rho} = \mathcal{O} s_\rho$ from Section 3 and Section 3.3 (Further remarks) of
*Hodge Theory for Entanglement Cohomology* (`arXiv:2410.12529v1`) under standard Lean axioms:

- Definition and algebraic properties of `gnsRestrictOp ρ O := O * supportProj ρ` (right support
  absorption `gnsRestrictOp_mul_supportProj`, idempotency `gnsRestrictOp_idem`, trace equality
  `trace_gnsRestrictOp_eq_trace_restrictOp`, and failure of left support absorption on a concrete
  $2 \times 2$ normalized pure state `exists_gnsRestrictOp_not_left_absorbed`).
- The GNS cochain complex (`GnsFormSubmodule`, `GnsForm`, `gnsDiff`, nilpotency
  `gnsDiff_comp_gnsDiff`, `GnsClosedFormSubmodule`, `GnsExactFormSubmodule`, `GnsCohomology`, and
  `gnsPoincarePolynomial`).
- Failure of palindromic symmetry of `gnsPoincarePolynomial` on the normalized tripartite GHZ
  state (`exists_gnsPoincarePolynomial_not_symm`), showing
  $\dim_{\mathbb{C}} H_{\mathrm{GNS}}^1 = 1$ and $\dim_{\mathbb{C}} H_{\mathrm{GNS}}^2 \ge 6$.

## Main declarations

- `Papers.arxiv-2410.12529.gnsRestrictOp`, `Papers.arxiv-2410.12529.gnsRestrictOp_def`,
  `Papers.arxiv-2410.12529.gnsRestrictOp_mul_supportProj`,
  `Papers.arxiv-2410.12529.gnsRestrictOp_idem`,
  `Papers.arxiv-2410.12529.trace_gnsRestrictOp_eq_trace_restrictOp`,
  `Papers.arxiv-2410.12529.exists_gnsRestrictOp_not_left_absorbed`,
  `Papers.arxiv-2410.12529.gnsRestrictOp_zero`, `Papers.arxiv-2410.12529.gnsRestrictOp_add`,
  `Papers.arxiv-2410.12529.gnsRestrictOp_smul`
- `Papers.arxiv-2410.12529.GnsFormSubmodule`,
  `Papers.arxiv-2410.12529.mem_gnsFormSubmodule_iff`, `Papers.arxiv-2410.12529.GnsForm`,
  `Papers.arxiv-2410.12529.GnsForm.ext`, `Papers.arxiv-2410.12529.GnsForm.gnsRestrictOp_eq`,
  `Papers.arxiv-2410.12529.GnsForm.mul_reducedSupportProj`
- `Papers.arxiv-2410.12529.gnsDiff`, `Papers.arxiv-2410.12529.gnsDiff_coe`,
  `Papers.arxiv-2410.12529.gnsDiff_comp_gnsDiff`, `Papers.arxiv-2410.12529.gnsDiff_gnsDiff`
- `Papers.arxiv-2410.12529.GnsClosedFormSubmodule`,
  `Papers.arxiv-2410.12529.gnsClosedFormSubmodule_def`,
  `Papers.arxiv-2410.12529.mem_gnsClosedFormSubmodule_iff`,
  `Papers.arxiv-2410.12529.GnsExactFormSubmodule`,
  `Papers.arxiv-2410.12529.gnsExactFormSubmodule_zero`,
  `Papers.arxiv-2410.12529.gnsExactFormSubmodule_succ`,
  `Papers.arxiv-2410.12529.mem_gnsExactFormSubmodule_succ_iff`,
  `Papers.arxiv-2410.12529.gns_exact_le_closed`, `Papers.arxiv-2410.12529.GnsCohomology`,
  `Papers.arxiv-2410.12529.gnsPoincarePolynomial`,
  `Papers.arxiv-2410.12529.gnsPoincarePolynomial_def`,
  `Papers.arxiv-2410.12529.coeff_gnsPoincarePolynomial`,
  `Papers.arxiv-2410.12529.exists_gnsPoincarePolynomial_not_symm`

## Source correspondence

Corresponds to `pra_v2.tex`:
- Section 3 (lines 950–957, Eq. (68)):
  `gnsRestrictOp`, `GnsFormSubmodule`, `GnsForm`, `gnsDiff`, `GnsCohomology`,
  `gnsPoincarePolynomial`.
- Section 3.3 Further remarks (lines 1511–1526, Eqs. (122)–(125)):
  `gnsRestrictOp_mul_supportProj`, `trace_gnsRestrictOp_eq_trace_restrictOp`,
  `exists_gnsRestrictOp_not_left_absorbed`, `gnsDiff_comp_gnsDiff`,
  `exists_gnsPoincarePolynomial_not_symm`.
-/

public section
noncomputable section

open Matrix
open scoped ComplexOrder

namespace Papers.arxiv_2410_12529

section GnsRestriction
variable {m : Type*} [Fintype m] [DecidableEq m]
/-- The GNS right-restriction $\mathcal{O}\|_{\rho} = \mathcal{O} s_\rho$ multiplying an operator
on the right by the support projection $s_\rho$ without multiplying on the left. -/
def gnsRestrictOp (ρ O : Matrix m m ℂ) : Matrix m m ℂ := O * supportProj ρ
theorem gnsRestrictOp_def (ρ O : Matrix m m ℂ) : gnsRestrictOp ρ O = O * supportProj ρ := by rfl
/-- Right-absorption of the support projection by `gnsRestrictOp`:
$(\mathcal{O}\|_{\rho}) s_\rho = \mathcal{O}\|_{\rho}$. -/
@[simp] theorem gnsRestrictOp_mul_supportProj (ρ O : Matrix m m ℂ) :
    gnsRestrictOp ρ O * supportProj ρ = gnsRestrictOp ρ O := by
  rw [gnsRestrictOp_def, Matrix.mul_assoc, supportProj_mul_self]
/-- Idempotency of the GNS right-restriction operator. -/
@[simp] theorem gnsRestrictOp_idem (ρ O : Matrix m m ℂ) :
    gnsRestrictOp ρ (gnsRestrictOp ρ O) = gnsRestrictOp ρ O := by
  rw [gnsRestrictOp_def, gnsRestrictOp_mul_supportProj]
/-- Inside a trace, the GNS right-restriction $\mathcal{O}\|_{\rho} = \mathcal{O} s_\rho$ coincides
with the two-sided commutant restriction $\mathcal{O}|_{\rho} = s_\rho \mathcal{O} s_\rho$ by
idempotency $s_\rho^2 = s_\rho$ and cyclicity of the trace. -/
theorem trace_gnsRestrictOp_eq_trace_restrictOp (ρ O : Matrix m m ℂ) :
    (gnsRestrictOp ρ O).trace = (restrictOp ρ O).trace := by
  calc (gnsRestrictOp ρ O).trace
      = (O * (supportProj ρ * supportProj ρ)).trace := by
          rw [gnsRestrictOp_def, supportProj_mul_self]
    _ = ((O * supportProj ρ) * supportProj ρ).trace := by rw [Matrix.mul_assoc]
    _ = (supportProj ρ * (O * supportProj ρ)).trace := Matrix.trace_mul_comm _ _
    _ = (restrictOp ρ O).trace := by rw [restrictOp_def, Matrix.mul_assoc]
/-- Concrete $2 \times 2$ normalized pure-state density matrix $\rho = \ket{0}\bra{0}$ and operator
$\mathcal{O} = \ket{1}\bra{0}$ satisfying $\mathcal{O}\|_{\rho} = \mathcal{O}$ while failing left
support absorption $s_\rho \mathcal{O} \ne \mathcal{O}$. -/
theorem exists_gnsRestrictOp_not_left_absorbed :
    ∃ ρ O : Matrix (Fin 2) (Fin 2) ℂ,
      (∃ ψ : Fin 2 → ℂ, IsNormalizedState ψ ∧ ρ = pureDensityMatrix ψ) ∧
      ρ.IsDensityMatrix ∧
      gnsRestrictOp ρ O = O ∧
      supportProj ρ * O ≠ O := by
  let ψ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := pureDensityMatrix ψ
  let O : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c ↦ if r = 1 ∧ c = 0 then 1 else 0
  have hψ : IsNormalizedState ψ := by rw [isNormalizedState_def, Fin.sum_univ_two]; simp [ψ]
  have hs : supportProj ρ = ρ := hψ.supportProj_pureDensityMatrix
  refine ⟨ρ, O, ⟨ψ, hψ, rfl⟩, hψ.isDensityMatrix_pureDensityMatrix, ?_, ?_⟩
  · rw [gnsRestrictOp_def, hs]
    ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [O, ρ, ψ, pureDensityMatrix_apply]
  · rw [hs]; intro hleft
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hleft
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h10
    simp [O, ρ, ψ, pureDensityMatrix_apply] at h10

@[simp] theorem gnsRestrictOp_zero (ρ : Matrix m m ℂ) : gnsRestrictOp ρ 0 = 0 := by
  rw [gnsRestrictOp_def, Matrix.zero_mul]
@[simp] theorem gnsRestrictOp_add (ρ O₁ O₂ : Matrix m m ℂ) :
    gnsRestrictOp ρ (O₁ + O₂) = gnsRestrictOp ρ O₁ + gnsRestrictOp ρ O₂ := by
  rw [gnsRestrictOp_def, gnsRestrictOp_def, gnsRestrictOp_def, Matrix.add_mul]
@[simp] theorem gnsRestrictOp_smul (ρ : Matrix m m ℂ) (c : ℂ) (O : Matrix m m ℂ) :
    gnsRestrictOp ρ (c • O) = c • gnsRestrictOp ρ O := by
  rw [gnsRestrictOp_def, gnsRestrictOp_def, Matrix.smul_mul]

variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- The $\mathbb{C}$-submodule $\Omega_{\mathrm{GNS}}^k(\rho) = \bigtimes_{|I| = k}
\Omega_{\mathrm{GNS}}^k(\rho_I)$ of GNS right-restricted $k$-forms satisfying
$\omega_I s_I = \omega_I$ for all $|I| = k$ (Section 3, Eq. (68) and Section 3.3, Eq. (122) of
`arXiv:2410.12529v1`). -/
def GnsFormSubmodule (ρ : FullOp α) (k : ℕ) : Submodule ℂ (RawFormTuple α k) where
  carrier := {ω | ∀ I : {I : Finset (Fin n) // I.card = k},
    gnsRestrictOp (reducedDensity ρ I.1) (ω I) = ω I}
  add_mem' {ω₁ ω₂} h₁ h₂ I := by rw [Pi.add_apply, gnsRestrictOp_add, h₁ I, h₂ I]
  zero_mem' I := by rw [Pi.zero_apply, gnsRestrictOp_zero]
  smul_mem' c {ω} h I := by rw [Pi.smul_apply, gnsRestrictOp_smul, h I]
@[simp] theorem mem_gnsFormSubmodule_iff {ρ : FullOp α} {k : ℕ} {ω : RawFormTuple α k} :
    ω ∈ GnsFormSubmodule ρ k ↔
      ∀ I : {I : Finset (Fin n) // I.card = k},
        gnsRestrictOp (reducedDensity ρ I.1) (ω I) = ω I := by rfl
/-- The space $\Omega_{\mathrm{GNS}}^k(\rho)$ of GNS right-restricted entanglement $k$-forms. -/
abbrev GnsForm (ρ : FullOp α) (k : ℕ) : Type _ := GnsFormSubmodule ρ k
/-- Componentwise extensionality for GNS $k$-forms in $\Omega_{\mathrm{GNS}}^k(\rho)$. -/
@[scoped ext] theorem GnsForm.ext {ρ : FullOp α} {k : ℕ} {ω η : GnsForm ρ k}
    (h : ∀ I : {I : Finset (Fin n) // I.card = k}, ω.1 I = η.1 I) : ω = η :=
  Subtype.ext (funext h)
@[simp] theorem GnsForm.gnsRestrictOp_eq {ρ : FullOp α} {k : ℕ} (ω : GnsForm ρ k)
    (I : {I : Finset (Fin n) // I.card = k}) :
    gnsRestrictOp (reducedDensity ρ I.1) (ω.1 I) = ω.1 I := ω.2 I
@[simp] theorem GnsForm.mul_reducedSupportProj {ρ : FullOp α} {k : ℕ} (ω : GnsForm ρ k)
    (I : {I : Finset (Fin n) // I.card = k}) :
    ω.1 I * reducedSupportProj ρ I.1 = ω.1 I := ω.2 I
private theorem gnsRestrictOp_reducedDensity_eq (ρ : FullOp α) (I : Finset (Fin n))
    (O : SubsysOp α I) :
    gnsRestrictOp (reducedDensity ρ I) O = O * reducedSupportProj ρ I := by
  rw [gnsRestrictOp_def, reducedSupportProj_def]
/-- The GNS coboundary differential $d_{\mathrm{GNS}}^k : \Omega_{\mathrm{GNS}}^k(\rho) \to
\Omega_{\mathrm{GNS}}^{k+1}(\rho)$, applying right support restriction $\cdot\,\|_{\rho_I}$ to
the antisymmetrized exterior sum. -/
def gnsDiff (ρ : FullOp α) (k : ℕ) : GnsForm ρ k →ₗ[ℂ] GnsForm ρ (k + 1) where
  toFun ω :=
    ⟨fun I ↦ gnsRestrictOp (reducedDensity ρ I.1)
      (((max k 1 : ℕ) : ℂ) • ∑ j ∈ I.1.attach,
        wedgeTensor {j.1} (I.1.erase j.1) I.1 1
          (ω.1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)),
     fun _ ↦ gnsRestrictOp_idem _ _⟩
  map_add' ω₁ ω₂ := by
    ext I x y; simp [wedgeTensor_add_right, Finset.sum_add_distrib, smul_add]
  map_smul' c ω := by
    ext I x y; simp [wedgeTensor_smul_right, ← Finset.smul_sum, smul_comm ((max k 1 : ℕ) : ℂ) c]
@[simp, grind =] theorem gnsDiff_coe (ρ : FullOp α) (k : ℕ) (ω : GnsForm ρ k)
    (I : {I : Finset (Fin n) // I.card = k + 1}) :
    (gnsDiff ρ k ω).1 I = gnsRestrictOp (reducedDensity ρ I.1)
      (((max k 1 : ℕ) : ℂ) • ∑ j ∈ I.1.attach,
        wedgeTensor {j.1} (I.1.erase j.1) I.1 1
          (ω.1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)) := by rfl
private lemma gns_sum_attach_erase_eq_zero_of_add_swap {ι V : Type*} [DecidableEq ι]
    [AddCommGroup V] [Module ℂ V] (S : Finset ι) (f : ∀ j ∈ S, ∀ k ∈ S.erase j, V)
    (hanti : ∀ (j : ι) (hj : j ∈ S) (k : ι) (hk : k ∈ S.erase j),
      f j hj k hk + f k (Finset.mem_of_mem_erase hk) j
        (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, hj⟩) = 0) :
    (∑ j ∈ S.attach, ∑ k ∈ (S.erase j.1).attach, f j.1 j.2 k.1 k.2) = 0 := by
  let g (p : ι × ι) : V :=
    if h : p.1 ∈ S ∧ p.2 ∈ S.erase p.1 then f p.1 h.1 p.2 h.2 else 0
  have hrew : (∑ j ∈ S.attach, ∑ k ∈ (S.erase j.1).attach, f j.1 j.2 k.1 k.2) =
      ∑ p ∈ S ×ˢ S, g p := by
    rw [Finset.sum_product, ← Finset.sum_attach S]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_subset (Finset.erase_subset j.1 S) fun k _ hk ↦ by
        dsimp only [g]; rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hk h.2))],
      ← Finset.sum_attach (S.erase j.1)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [g]; exact (dite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨j.2, k.2⟩))).symm
  have hswap : (∑ p ∈ S ×ˢ S, g p) = ∑ p ∈ S ×ˢ S, g p.swap :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2,
        (Finset.mem_product.mp hp).1⟩) (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2,
        (Finset.mem_product.mp hp).1⟩, Prod.swap_swap p⟩) (fun _ _ ↦ rfl)
  have hsum_zero : ∀ p ∈ S ×ˢ S, g p + g p.swap = 0 := by
    rintro ⟨j, k⟩ hp; rcases Finset.mem_product.mp hp with ⟨hj, hk⟩
    by_cases hjk : k = j
    · subst hjk
      have hg0 : g (k, k) = 0 := by
        dsimp only [g]; rw [dite_eq_right_iff.mpr (by simp)]
      rw [Prod.swap_prod_mk, hg0, add_zero]
    · have hk_er : k ∈ S.erase j := Finset.mem_erase.mpr ⟨hjk, hk⟩
      have hj_er : j ∈ S.erase k := Finset.mem_erase.mpr ⟨Ne.symm hjk, hj⟩
      have hg1 : g (j, k) = f j hj k hk_er := by
        dsimp only [g]; simp only [hj, hk_er, and_self, ↓reduceDIte]
      have hg2 : g (k, j) = f k hk j hj_er := by
        dsimp only [g]; simp only [hk, hj_er, and_self, ↓reduceDIte]
      rw [Prod.swap_prod_mk, hg1, hg2]; exact hanti j hj k hk_er
  have h2 : (2 : ℂ) • (∑ p ∈ S ×ˢ S, g p) = 0 := by
    rw [two_smul]; conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero hsum_zero
  rw [hrew]; calc ∑ p ∈ S ×ˢ S, g p
      = (2⁻¹ : ℂ) • (2 : ℂ) • ∑ p ∈ S ×ˢ S, g p := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]
/-- **Nilpotency of the GNS coboundary differential ($d_{\mathrm{GNS}}^{k+1} \circ
d_{\mathrm{GNS}}^k = 0$)**: for any positive semidefinite $\rho$ and degree $k \in \mathbb{N}$,
`gnsDiff ρ (k + 1) ∘ₗ gnsDiff ρ k = 0`. -/
theorem gnsDiff_comp_gnsDiff {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) :
    (gnsDiff ρ (k + 1)).comp (gnsDiff ρ k) = 0 := by
  apply LinearMap.ext; intro ω; apply GnsForm.ext; intro I
  change (gnsDiff ρ (k + 1) (gnsDiff ρ k ω)).1 I = 0
  let c₀ : ℂ := ((max k 1 : ℕ) : ℂ); let sI := reducedSupportProj ρ I.1
  let f : ∀ j ∈ I.1, ∀ m ∈ I.1.erase j, SubsysOp α I.1 := fun j hj m hm ↦
    ((shuffleSign {j} (I.1.erase j) * shuffleSign {m} ((I.1.erase j).erase m) : ℤ) : ℂ) •
      (liftSubsysOp ((Finset.erase_subset m (I.1.erase j)).trans (Finset.erase_subset j I.1))
          (ω.1 ⟨(I.1.erase j).erase m,
            card_erase_of_mem_of_card_eq (card_erase_of_mem_of_card_eq I.2 hj) hm⟩) * sI)
  have hterm (j : {x // x ∈ I.1}) : gnsRestrictOp (reducedDensity ρ I.1)
      (wedgeTensor {j.1} (I.1.erase j.1) I.1 1
        ((gnsDiff ρ k ω).1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)) =
      c₀ • ∑ m ∈ (I.1.erase j.1).attach, f j.1 j.2 m.1 m.2 := by
    let hj : I.1.erase j.1 ⊆ I.1 := Finset.erase_subset j.1 I.1
    rw [wedgeTensor_singleton_erase_one_left j.2, gnsDiff_coe, gnsRestrictOp_smul]
    simp only [gnsRestrictOp_def, ← reducedSupportProj_def]; rw [liftSubsysOp_mul]
    have habsorb (X : SubsysOp α (I.1.erase j.1)) :
        (liftSubsysOp hj X * liftSubsysOp hj (reducedSupportProj ρ (I.1.erase j.1))) * sI =
          liftSubsysOp hj X * sI := by
      rw [Matrix.mul_assoc, liftSubsysOp_reducedSupportProj_mul hρ hj]
    rw [habsorb, liftSubsysOp_smul, Matrix.smul_mul,
      smul_comm (shuffleSign {j.1} (I.1.erase j.1) : ℂ) c₀]
    congr 1; rw [liftSubsysOp_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [wedgeTensor_singleton_erase_one_left m.2, liftSubsysOp_smul, liftSubsysOp_liftSubsysOp]
    simp only [f, Matrix.smul_mul, smul_smul, Int.cast_mul]
  have hsum_comm : gnsRestrictOp (reducedDensity ρ I.1) (∑ j ∈ I.1.attach,
      wedgeTensor {j.1} (I.1.erase j.1) I.1 1
        ((gnsDiff ρ k ω).1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)) =
      ∑ j ∈ I.1.attach, gnsRestrictOp (reducedDensity ρ I.1)
        (wedgeTensor {j.1} (I.1.erase j.1) I.1 1
          ((gnsDiff ρ k ω).1 ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩)) := by
    simp only [gnsRestrictOp_def, Finset.sum_mul]
  rw [gnsDiff_coe, gnsRestrictOp_smul, hsum_comm]; simp_rw [hterm, ← Finset.smul_sum, smul_smul]
  suffices hzero : (∑ j ∈ I.1.attach, ∑ m ∈ (I.1.erase j.1).attach, f j.1 j.2 m.1 m.2) = 0 by
    rw [hzero, smul_zero]
  refine gns_sum_attach_erase_eq_zero_of_add_swap I.1 f fun j hj m hm ↦ ?_
  have hmj : m ≠ j := Finset.ne_of_mem_erase hm
  have hmI : m ∈ I.1 := Finset.mem_of_mem_erase hm
  have hjm : j ∈ I.1.erase m := Finset.mem_erase.mpr ⟨hmj.symm, hj⟩
  let L := (I.1.erase j).erase m
  have hL_comm : (I.1.erase m).erase j = L := Finset.erase_right_comm
  have hjL : j ∉ L := by rw [← hL_comm]; exact Finset.notMem_erase j (I.1.erase m)
  have hmL : m ∉ L := Finset.notMem_erase m (I.1.erase j)
  have hsign : shuffleSign {j} (I.1.erase j) * shuffleSign {m} ((I.1.erase j).erase m) =
      -(shuffleSign {m} (I.1.erase m) * shuffleSign {j} ((I.1.erase m).erase j)) := by
    change shuffleSign {j} (I.1.erase j) * shuffleSign {m} L =
      -(shuffleSign {m} (I.1.erase m) * shuffleSign {j} ((I.1.erase m).erase j))
    rw [hL_comm, ← Finset.insert_erase hm, ← show insert j L = I.1.erase m by
      rw [← hL_comm, Finset.insert_erase hjm]]
    exact shuffleSign_singleton_insert_anticomm hmj.symm hjL hmL
  have hmat : liftSubsysOp ((Finset.erase_subset j (I.1.erase m)).trans (Finset.erase_subset m I.1))
        (ω.1 ⟨(I.1.erase m).erase j,
          card_erase_of_mem_of_card_eq (card_erase_of_mem_of_card_eq I.2 hmI) hjm⟩) =
      liftSubsysOp ((Finset.erase_subset m (I.1.erase j)).trans (Finset.erase_subset j I.1))
        (ω.1 ⟨(I.1.erase j).erase m,
          card_erase_of_mem_of_card_eq (card_erase_of_mem_of_card_eq I.2 hj) hm⟩) := by
    have hcongr : ∀ {J₁ J₂ : Finset (Fin n)} (hJ : J₁ = J₂) (hJ₁ : J₁ ⊆ I.1) (hJ₂ : J₂ ⊆ I.1)
        (h₁ : J₁.card = k) (h₂ : J₂.card = k),
        liftSubsysOp hJ₁ (ω.1 ⟨J₁, h₁⟩) = liftSubsysOp hJ₂ (ω.1 ⟨J₂, h₂⟩) := by
      intro J₁ J₂ hJ hJ₁ hJ₂ h₁ h₂; subst hJ; rfl
    exact hcongr hL_comm _ _ _ _
  dsimp only [f]; rw [hmat, hsign, Int.cast_neg, neg_smul, neg_add_cancel]
@[simp] theorem gnsDiff_gnsDiff {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) (ω : GnsForm ρ k) :
    gnsDiff ρ (k + 1) (gnsDiff ρ k ω) = 0 := LinearMap.congr_fun (gnsDiff_comp_gnsDiff hρ k) ω
/-- The submodule $\ker(d_{\mathrm{GNS}}^k) \subseteq \Omega_{\mathrm{GNS}}^k(\rho)$ of closed
GNS $k$-forms. -/
def GnsClosedFormSubmodule (ρ : FullOp α) (k : ℕ) : Submodule ℂ (GnsForm ρ k) :=
  LinearMap.ker (gnsDiff ρ k)
theorem gnsClosedFormSubmodule_def (ρ : FullOp α) (k : ℕ) :
    GnsClosedFormSubmodule ρ k = LinearMap.ker (gnsDiff ρ k) := by rfl
@[simp] theorem mem_gnsClosedFormSubmodule_iff {ρ : FullOp α} {k : ℕ} {ω : GnsForm ρ k} :
    ω ∈ GnsClosedFormSubmodule ρ k ↔ gnsDiff ρ k ω = 0 := LinearMap.mem_ker
/-- The submodule $\mathrm{im}(d_{\mathrm{GNS}}^{k-1}) \subseteq \Omega_{\mathrm{GNS}}^k(\rho)$
of exact GNS $k$-forms ($\bot$ for $k = 0$ and $\mathrm{range}(d_{\mathrm{GNS}}^{k-1})$ for
$k \ge 1$). -/
def GnsExactFormSubmodule (ρ : FullOp α) : ∀ k : ℕ, Submodule ℂ (GnsForm ρ k)
  | 0 => ⊥
  | k + 1 => LinearMap.range (gnsDiff ρ k)
@[simp] theorem gnsExactFormSubmodule_zero (ρ : FullOp α) : GnsExactFormSubmodule ρ 0 = ⊥ := by rfl
@[simp] theorem gnsExactFormSubmodule_succ (ρ : FullOp α) (k : ℕ) :
    GnsExactFormSubmodule ρ (k + 1) = LinearMap.range (gnsDiff ρ k) := by rfl
theorem mem_gnsExactFormSubmodule_succ_iff {ρ : FullOp α} {k : ℕ} {ω : GnsForm ρ (k + 1)} :
    ω ∈ GnsExactFormSubmodule ρ (k + 1) ↔ ∃ η : GnsForm ρ k, gnsDiff ρ k η = ω :=
  LinearMap.mem_range
/-- Every exact GNS $k$-form is closed ($\mathrm{im}(d_{\mathrm{GNS}}^{k-1}) \subseteq
\ker(d_{\mathrm{GNS}}^k)$). -/
theorem gns_exact_le_closed {ρ : FullOp α} (hρ : ρ.PosSemidef) (k : ℕ) :
    GnsExactFormSubmodule ρ k ≤ GnsClosedFormSubmodule ρ k := by
  cases k with | zero => exact bot_le | succ k => rintro _ ⟨η, rfl⟩; exact gnsDiff_gnsDiff hρ k η
/-- The $k$-th GNS cohomology vector space
$H_{\mathrm{GNS}}^k(\rho) = \ker(d_{\mathrm{GNS}}^k) / \mathrm{im}(d_{\mathrm{GNS}}^{k-1})$. -/
abbrev GnsCohomology (ρ : FullOp α) (k : ℕ) : Type _ :=
  GnsClosedFormSubmodule ρ k ⧸
    (GnsExactFormSubmodule ρ k).comap (GnsClosedFormSubmodule ρ k).subtype
/-- The Poincaré polynomial
$P_{\mathrm{GNS}, n-2}(x) = \sum_{k=1}^{n-1} \dim_{\mathbb{C}}(H_{\mathrm{GNS}}^k(\rho))\, x^{k-1}$
collecting the interior GNS cohomology dimensions of an $n$-partite operator $\rho$. -/
def gnsPoincarePolynomial (ρ : FullOp α) : Polynomial ℕ :=
  ∑ k ∈ Finset.Icc 1 (n - 1),
    Polynomial.monomial (k - 1) (Module.finrank ℂ (GnsCohomology ρ k))
theorem gnsPoincarePolynomial_def (ρ : FullOp α) :
    gnsPoincarePolynomial ρ = ∑ k ∈ Finset.Icc 1 (n - 1),
      Polynomial.monomial (k - 1) (Module.finrank ℂ (GnsCohomology ρ k)) := by rfl
/-- The $j$-th coefficient of `gnsPoincarePolynomial ρ` equals
$\dim_{\mathbb{C}}(H_{\mathrm{GNS}}^{j+1}(\rho))$ for $2 \le n$ and $j \le n - 2$, and $0$
otherwise. -/
@[simp] theorem coeff_gnsPoincarePolynomial (ρ : FullOp α) (j : ℕ) :
    (gnsPoincarePolynomial ρ).coeff j =
      if 2 ≤ n ∧ j ≤ n - 2 then Module.finrank ℂ (GnsCohomology ρ (j + 1)) else 0 := by
  rw [gnsPoincarePolynomial_def, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial]
  split_ifs with hj
  · have hmem : j + 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single_of_mem (j + 1) hmem fun k hk hne ↦ by
      have := (Finset.mem_Icc.mp hk).1; simp [show k - 1 ≠ j by omega]]; simp
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩; simp [show k - 1 ≠ j by omega]
private abbrev ghz3Rho : FullOp (QubitSubsys 3) := pureDensityMatrix tripartiteGHZState
private lemma ghz3_card_subsets (k : ℕ) :
    Fintype.card {I : Finset (Fin 3) // I.card = k} = Nat.choose 3 k := by
  let e : {I : Finset (Fin 3) // I.card = k} ≃
      {I : Finset (Fin 3) // I ∈ (Finset.univ : Finset (Fin 3)).powersetCard k} :=
    ⟨fun I ↦ ⟨I.1, Finset.mem_powersetCard_univ.mpr I.2⟩,
     fun I ↦ ⟨I.1, Finset.mem_powersetCard_univ.mp I.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
private lemma ghz3_subsysIdx_singleton_cases {i : Fin 3}
    (x : SubsysIdx (QubitSubsys 3) {i}) : x = (fun _ ↦ 0) ∨ x = (fun _ ↦ 1) := by
  have hv : x ⟨i, Finset.mem_singleton_self i⟩ = 0 ∨ x ⟨i, Finset.mem_singleton_self i⟩ = 1 := by
    generalize x ⟨i, Finset.mem_singleton_self i⟩ = q; fin_cases q <;> simp
  rcases hv with h0 | h1
  · left; funext ⟨j, hj⟩; obtain rfl : j = i := Finset.mem_singleton.mp hj; exact h0
  · right; funext ⟨j, hj⟩; obtain rfl : j = i := Finset.mem_singleton.mp hj; exact h1
private lemma reducedSupportProj_ghz3Rho_card_one (I : {I : Finset (Fin 3) // I.card = 1}) :
    reducedSupportProj ghz3Rho I.1 = 1 := by
  rcases I with ⟨I, hI⟩; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  change reducedSupportProj (pureDensityMatrix tripartiteGHZState) {i} = 1
  rw [tripartiteGHZState_def, reducedSupportProj_ghzState (n := 3) (by simp) (by simp)]
  have h01 : ((fun _ : ({i} : Finset (Fin 3)) ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
    Fin.zero_ne_one (congrFun h ⟨i, Finset.mem_singleton_self i⟩)
  ext x y; rcases ghz3_subsysIdx_singleton_cases x with rfl | rfl <;>
    rcases ghz3_subsysIdx_singleton_cases y with rfl | rfl <;>
    simp [ketZeroSubsys_apply, ketOneSubsys_apply, pureDensityMatrix_apply, h01, h01.symm]
private lemma finrank_gnsForm_ghz3Rho_zero : Module.finrank ℂ (GnsForm ghz3Rho 0) = 1 := by
  have hs0 : reducedSupportProj ghz3Rho ∅ = 1 :=
    reducedSupportProj_empty_of_isDensityMatrix
      isNormalizedState_tripartiteGHZState.isDensityMatrix_pureDensityMatrix
  let e0 : ℂ ≃ₗ[ℂ] GnsForm ghz3Rho 0 :=
    { toFun := fun c ↦ ⟨fun I ↦ c • reducedSupportProj ghz3Rho I.1,
        fun I ↦ by dsimp only; rw [gnsRestrictOp_smul, gnsRestrictOp_reducedDensity_eq ghz3Rho,
          reducedSupportProj_mul_self]⟩
      map_add' := fun _ _ ↦ by ext I x y; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext I x y; simp [mul_assoc]
      invFun := fun ω ↦ ω.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx emptySubsysIdx
      left_inv := fun c ↦ by simp [hs0]
      right_inv := fun ω ↦ by
        ext ⟨I, hI⟩ x y; obtain rfl : I = ∅ := Finset.card_eq_zero.mp hI
        rw [Subsingleton.elim x emptySubsysIdx, Subsingleton.elim y emptySubsysIdx]; simp [hs0] }
  rw [← e0.finrank_eq, Module.finrank_self]
private lemma finrank_gnsForm_ghz3Rho_one : Module.finrank ℂ (GnsForm ghz3Rho 1) = 12 := by
  have htop : GnsFormSubmodule ghz3Rho 1 = ⊤ := by
    rw [eq_top_iff]; intro ω _ I
    rw [gnsRestrictOp_reducedDensity_eq ghz3Rho, reducedSupportProj_ghz3Rho_card_one I,
      Matrix.mul_one]
  change Module.finrank ℂ (GnsFormSubmodule ghz3Rho 1) = 12
  rw [(LinearEquiv.ofTop (GnsFormSubmodule ghz3Rho 1) htop).finrank_eq]
  change Module.finrank ℂ (∀ I : {I : Finset (Fin 3) // I.card = 1},
    SubsysOp (QubitSubsys 3) I.1) = 12
  rw [Module.finrank_pi_fintype]
  have hterm (I : {I : Finset (Fin 3) // I.card = 1}) :
      Module.finrank ℂ (SubsysOp (QubitSubsys 3) I.1) = 4 := by
    change Module.finrank ℂ (SubsysIdx (QubitSubsys 3) I.1 → SubsysIdx (QubitSubsys 3) I.1 → ℂ) = 4
    rw [Module.finrank_pi_fintype]; simp_rw [Module.finrank_pi]; simp [Fintype.card_pi, I.2]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ghz3_card_subsets 1, smul_eq_mul]; decide
private lemma finrank_gnsExactFormSubmodule_ghz3Rho_one :
    Module.finrank ℂ (GnsExactFormSubmodule ghz3Rho 1) = 1 := by
  have hker : LinearMap.ker (gnsDiff ghz3Rho 0) = ⊥ := by
    rw [eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
    have hd0 : (gnsDiff ghz3Rho 0 ω).1 ⟨{0}, Finset.card_singleton 0⟩
        (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by rw [LinearMap.mem_ker.mp hω]; rfl
    rw [gnsDiff_coe, gnsRestrictOp_reducedDensity_eq ghz3Rho,
      reducedSupportProj_ghz3Rho_card_one _, Matrix.mul_one] at hd0
    have hmax : ((max 0 1 : ℕ) : ℂ) = 1 := by norm_num
    have hatt : ({0} : Finset (Fin 3)).attach = {⟨0, Finset.mem_singleton_self 0⟩} := by
      ext ⟨x, hx⟩; simp [Finset.mem_singleton.mp hx]
    have hsign : shuffleSign {0} (({0} : Finset (Fin 3)).erase 0) = 1 := by
      rw [Finset.erase_singleton 0, shuffleSign_empty_right]
    rw [hmax, one_smul, hatt, Finset.sum_singleton] at hd0
    have hd0' := congr_fun₂ (wedgeTensor_singleton_erase_one_left (Finset.mem_singleton_self 0)
      (ω.1 ⟨({0} : Finset (Fin 3)).erase 0,
        card_erase_of_mem_of_card_eq (Finset.card_singleton 0) (Finset.mem_singleton_self 0)⟩))
      (fun _ ↦ 0) (fun _ ↦ 0)
    rw [hd0', hsign, Int.cast_one, one_smul, liftSubsysOp_apply] at hd0
    simp only [↓reduceIte] at hd0
    have hc0 : ω.1 ⟨∅, Finset.card_empty⟩ emptySubsysIdx emptySubsysIdx = 0 := by
      have hconst : ∀ {J₁ J₂ : Finset (Fin 3)} (hJ : J₁ = J₂) (h₁ : J₁.card = 0)
          (h₂ : J₂.card = 0) (u₁ v₁ : SubsysIdx (QubitSubsys 3) J₁)
          (u₂ v₂ : SubsysIdx (QubitSubsys 3) J₂),
          ω.1 ⟨J₁, h₁⟩ u₁ v₁ = ω.1 ⟨J₂, h₂⟩ u₂ v₂ := by
        intro J₁ J₂ hJ h₁ h₂ u₁ v₁ u₂ v₂; subst hJ
        have hu : u₁ = u₂ := by ext i; exfalso; have := Finset.card_eq_zero.mp h₁; aesop
        have hv : v₁ = v₂ := by ext i; exfalso; have := Finset.card_eq_zero.mp h₁; aesop
        subst hu; subst hv; rfl
      rw [← hconst (Finset.erase_singleton 0) _ Finset.card_empty _ _ emptySubsysIdx
        emptySubsysIdx]
      exact hd0
    ext ⟨I, hI⟩ x y; obtain rfl : I = ∅ := Finset.card_eq_zero.mp hI
    rw [Subsingleton.elim x emptySubsysIdx, Subsingleton.elim y emptySubsysIdx]; exact hc0
  have hrank := LinearMap.finrank_range_add_finrank_ker (gnsDiff ghz3Rho 0)
  rw [hker, finrank_bot, add_zero, finrank_gnsForm_ghz3Rho_zero, ← gnsExactFormSubmodule_succ]
    at hrank
  exact hrank
private def ghz3OneEntry (i : Fin 3) (u v : Fin 2) (ω : RawFormTuple (QubitSubsys 3) 1) : ℂ :=
  ω ⟨{i}, Finset.card_singleton i⟩ (fun _ ↦ u) (fun _ ↦ v)
private lemma reducedSupportProj_ghz3Rho_card_two_apply_const
    (I : {I : Finset (Fin 3) // I.card = 2}) (z : SubsysIdx (QubitSubsys 3) I.1) (c : Fin 2) :
    reducedSupportProj ghz3Rho I.1 z (fun _ ↦ c) = if z = (fun _ ↦ c) then 1 else 0 := by
  change reducedSupportProj (pureDensityMatrix tripartiteGHZState) I.1 z (fun _ ↦ c) = _
  rw [tripartiteGHZState_def, reducedSupportProj_ghzState (n := 3) (by omega) (by omega)]
  obtain ⟨a, b, _, hI⟩ := Finset.card_eq_two.mp I.2
  have h01 : ((fun _ : I.1 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
    Fin.zero_ne_one (congrFun h ⟨a, hI ▸ Finset.mem_insert_self a {b}⟩)
  fin_cases c <;> by_cases hz : z = (fun _ ↦ 0) <;> by_cases hz1 : z = (fun _ ↦ 1) <;>
    simp_all [ketZeroSubsys_apply, ketOneSubsys_apply, pureDensityMatrix_apply, h01.symm]
private lemma gnsDiff_ghz3Rho_one_pair_apply_const (ω : GnsForm ghz3Rho 1) {a b : Fin 3}
    (hab : a < b) (I : {I : Finset (Fin 3) // I.card = 2}) (hI : I.1 = {a, b})
    (x : SubsysIdx (QubitSubsys 3) I.1) (c : Fin 2) :
    (gnsDiff ghz3Rho 1 ω).1 I x (fun _ ↦ c) =
      (if x ⟨a, hI ▸ Finset.mem_insert_self a {b}⟩ = c then 1 else 0) *
        ghz3OneEntry b (x ⟨b, hI ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩) c ω.1 -
      ghz3OneEntry a (x ⟨a, hI ▸ Finset.mem_insert_self a {b}⟩) c ω.1 *
        (if x ⟨b, hI ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩ =
          c then 1 else 0) := by
  have hne : a ≠ b := ne_of_lt hab
  have ha : a ∈ I.1 := by rw [hI]; exact Finset.mem_insert_self a {b}
  have hb : b ∈ I.1 := by rw [hI]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hera : I.1.erase a = {b} := by rw [hI, Finset.erase_insert (Finset.notMem_singleton.mpr hne)]
  have herb : I.1.erase b = {a} := by
    rw [hI, Finset.pair_comm a b, Finset.erase_insert (Finset.notMem_singleton.mpr hne.symm)]
  have hatt : I.1.attach = {⟨a, ha⟩, ⟨b, hb⟩} := by
    ext ⟨u, hu⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq, true_iff]; rw [hI, Finset.mem_insert, Finset.mem_singleton] at hu; exact hu
  have hdiff : (gnsDiff ghz3Rho 1 ω).1 I =
      (wedgeTensor {a} {b} I.1 1 (ω.1 ⟨{b}, Finset.card_singleton b⟩) -
        wedgeTensor {a} {b} I.1 (ω.1 ⟨{a}, Finset.card_singleton a⟩) 1) *
        reducedSupportProj ghz3Rho I.1 := by
    rw [gnsDiff_coe, gnsRestrictOp_reducedDensity_eq ghz3Rho]
    simp only [Nat.max_self, Nat.cast_one, one_smul]; congr 1
    rw [hatt, Finset.sum_pair (fun h ↦ hne (Subtype.mk.inj h))]
    have hcongr_b : wedgeTensor {a} (I.1.erase a) I.1 1
        (ω.1 ⟨I.1.erase a, card_erase_of_mem_of_card_eq I.2 ha⟩) =
        wedgeTensor {a} {b} I.1 1 (ω.1 ⟨{b}, Finset.card_singleton b⟩) := by
      have hsub : ∀ {J₁ J₂ : Finset (Fin 3)} (hJ : J₁ = J₂) (h₁ : J₁.card = 1) (h₂ : J₂.card = 1),
          wedgeTensor {a} J₁ I.1 1 (ω.1 ⟨J₁, h₁⟩) = wedgeTensor {a} J₂ I.1 1 (ω.1 ⟨J₂, h₂⟩) := by
        intro J₁ J₂ hJ h₁ h₂; subst hJ; rfl
      exact hsub hera _ _
    have hcongr_a : wedgeTensor {b} (I.1.erase b) I.1 1
        (ω.1 ⟨I.1.erase b, card_erase_of_mem_of_card_eq I.2 hb⟩) =
        wedgeTensor {b} {a} I.1 1 (ω.1 ⟨{a}, Finset.card_singleton a⟩) := by
      have hsub : ∀ {J₁ J₂ : Finset (Fin 3)} (hJ : J₁ = J₂) (h₁ : J₁.card = 1) (h₂ : J₂.card = 1),
          wedgeTensor {b} J₁ I.1 1 (ω.1 ⟨J₁, h₁⟩) = wedgeTensor {b} J₂ I.1 1 (ω.1 ⟨J₂, h₂⟩) := by
        intro J₁ J₂ hJ h₁ h₂; subst hJ; rfl
      exact hsub herb _ _
    rw [hcongr_b, hcongr_a,
      wedgeTensor_comm {a} {b} I.1 (ω.1 ⟨{a}, Finset.card_singleton a⟩) 1]
    simp [sub_eq_add_neg]
  have hU : ({a} : Finset (Fin 3)) ∪ {b} = I.1 := by rw [hI]; ext u; simp
  have hD : Disjoint ({a} : Finset (Fin 3)) {b} := Finset.disjoint_singleton.mpr hne
  have hsign : shuffleSign {a} {b} = 1 := (shuffleSign_singleton_pair_of_lt hab).1
  rw [hdiff, Matrix.mul_apply]; simp_rw [reducedSupportProj_ghz3Rho_card_two_apply_const]
  rw [Finset.sum_eq_single_of_mem (fun _ ↦ c) (Finset.mem_univ _) fun z _ hzc ↦ by simp [hzc]]
  simp only [↓reduceIte, mul_one, Matrix.sub_apply]
  rw [wedgeTensor_apply_of_union_eq_of_disjoint hU hD (Finset.singleton_subset_iff.mpr ha)
      (Finset.singleton_subset_iff.mpr hb),
    wedgeTensor_apply_of_union_eq_of_disjoint hU hD (Finset.singleton_subset_iff.mpr ha)
      (Finset.singleton_subset_iff.mpr hb),
    hsign, Int.cast_one, one_mul, one_mul]
  simp_rw [Matrix.one_apply]
  have hsub {s : Fin 3} (hs : s ∈ I.1) : (restrictSubsys (Finset.singleton_subset_iff.mpr hs) x =
      restrictSubsys (Finset.singleton_subset_iff.mpr hs) (fun _ ↦ c)) ↔ x ⟨s, hs⟩ = c := by
    refine ⟨fun h ↦ congrFun h ⟨s, Finset.mem_singleton_self s⟩, fun h ↦ ?_⟩
    funext ⟨u, hu⟩; obtain rfl : u = s := Finset.mem_singleton.mp hu; exact h
  have hr {s : Fin 3} (hs : s ∈ I.1) : ω.1 ⟨{s}, Finset.card_singleton s⟩
        (restrictSubsys (Finset.singleton_subset_iff.mpr hs) x)
        (restrictSubsys (Finset.singleton_subset_iff.mpr hs) (fun _ ↦ c)) =
      ghz3OneEntry s (x ⟨s, hs⟩) c ω.1 := by
    have hx_eq : restrictSubsys (Finset.singleton_subset_iff.mpr hs) x = fun _ ↦ x ⟨s, hs⟩ := by
      funext ⟨u, hu⟩; obtain rfl : u = s := Finset.mem_singleton.mp hu; rfl
    rw [hx_eq]; rfl
  rw [hr hb, hr ha, if_congr (hsub ha) rfl rfl, if_congr (hsub hb) rfl rfl]
private lemma finrank_gnsClosedFormSubmodule_ghz3Rho_one :
    Module.finrank ℂ (GnsClosedFormSubmodule ghz3Rho 1) = 2 := by
  let F : GnsClosedFormSubmodule ghz3Rho 1 →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun ω ↦ (ghz3OneEntry 0 0 0 ω.1.1, ghz3OneEntry 0 1 1 ω.1.1)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let mkDiag (p : ℂ × ℂ) : GnsForm ghz3Rho 1 :=
    ⟨fun _ ↦ Matrix.of fun x y ↦ if x = y then (if x = (fun _ ↦ 0) then p.1 else p.2) else 0,
     fun I ↦ by rw [gnsRestrictOp_reducedDensity_eq ghz3Rho,
       reducedSupportProj_ghz3Rho_card_one I, Matrix.mul_one]⟩
  have hmk_closed (p : ℂ × ℂ) : mkDiag p ∈ GnsClosedFormSubmodule ghz3Rho 1 := by
    rw [mem_gnsClosedFormSubmodule_iff]; apply GnsForm.ext; intro I; ext x y
    obtain ⟨a, b, hab_ne, hIab⟩ := Finset.card_eq_two.mp I.2
    have hcase {u v : Fin 3} (huv : u < v) (hIuv : I.1 = {u, v}) :
        (gnsDiff ghz3Rho 1 (mkDiag p)).1 I x y = 0 := by
      have hu : u ∈ I.1 := by rw [hIuv]; exact Finset.mem_insert_self u {v}
      have hv : v ∈ I.1 := by
        rw [hIuv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have hmk_val {s : Fin 3} (q : Fin 2) (c : Fin 2) :
          ghz3OneEntry s q c (mkDiag p).1 =
            if q = c then (if q = 0 then p.1 else p.2) else 0 := by
        dsimp only [ghz3OneEntry, mkDiag, Matrix.of_apply]
        have h01 : ((fun _ : ({s} : Finset (Fin 3)) ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
          Fin.zero_ne_one (congrFun h ⟨s, Finset.mem_singleton_self s⟩)
        fin_cases q <;> fin_cases c
        · simp
        · simp [h01]
        · simp [h01.symm]
        · simp [h01.symm]
      by_cases hy : y = (fun _ ↦ 0) ∨ y = (fun _ ↦ 1)
      · have hxu : x ⟨u, hu⟩ = 0 ∨ x ⟨u, hu⟩ = 1 := by
          generalize x ⟨u, hu⟩ = q; fin_cases q <;> simp
        have hxv : x ⟨v, hv⟩ = 0 ∨ x ⟨v, hv⟩ = 1 := by
          generalize x ⟨v, hv⟩ = q; fin_cases q <;> simp
        rcases hy with rfl | rfl
        · rw [gnsDiff_ghz3Rho_one_pair_apply_const (mkDiag p) huv I hIuv x 0,
            hmk_val, hmk_val]
          rcases hxu with hxu | hxu <;> rcases hxv with hxv | hxv <;> simp [hxu, hxv]
        · rw [gnsDiff_ghz3Rho_one_pair_apply_const (mkDiag p) huv I hIuv x 1,
            hmk_val, hmk_val]
          rcases hxu with hxu | hxu <;> rcases hxv with hxv | hxv <;> simp [hxu, hxv]
      · push Not at hy
        rw [gnsDiff_coe, gnsRestrictOp_reducedDensity_eq ghz3Rho, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        have hcol : reducedSupportProj ghz3Rho I.1 z y = 0 := by
          change reducedSupportProj (pureDensityMatrix tripartiteGHZState) I.1 z y = 0
          rw [tripartiteGHZState_def, reducedSupportProj_ghzState (n := 3) (by omega) (by omega)]
          simp [ketZeroSubsys_apply, ketOneSubsys_apply, pureDensityMatrix_apply, hy.1, hy.2]
        rw [hcol, mul_zero]
    rcases lt_or_gt_of_ne hab_ne with hab | hba
    · exact hcase hab hIab
    · exact hcase hba (hIab.trans (Finset.pair_comm a b))
  let G : ℂ × ℂ →ₗ[ℂ] GnsClosedFormSubmodule ghz3Rho 1 :=
    { toFun := fun p ↦ ⟨mkDiag p, hmk_closed p⟩
      map_add' := fun _ _ ↦ by
        apply Subtype.ext; apply GnsForm.ext; intro I; ext x y
        simp only [Submodule.coe_add, Pi.add_apply, Matrix.add_apply, mkDiag, Matrix.of_apply]
        split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        apply Subtype.ext; apply GnsForm.ext; intro I; ext x y
        simp only [SetLike.val_smul, Pi.smul_apply, Matrix.smul_apply, mkDiag, Matrix.of_apply,
          smul_eq_mul]; split_ifs <;> simp }
  have hFinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
    have h0_00 : ghz3OneEntry 0 0 0 ω.1.1 = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hω)
    have h0_11 : ghz3OneEntry 0 1 1 ω.1.1 = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hω)
    have hd0 : gnsDiff ghz3Rho 1 ω.1 = 0 := mem_gnsClosedFormSubmodule_iff.mp ω.2
    have hpair {a b : Fin 3} (hab : a < b) :
        ghz3OneEntry b 0 0 ω.1.1 = ghz3OneEntry a 0 0 ω.1.1 ∧
        ghz3OneEntry b 1 1 ω.1.1 = ghz3OneEntry a 1 1 ω.1.1 ∧
        ghz3OneEntry a 0 1 ω.1.1 = 0 ∧ ghz3OneEntry a 1 0 ω.1.1 = 0 ∧
        ghz3OneEntry b 0 1 ω.1.1 = 0 ∧ ghz3OneEntry b 1 0 ω.1.1 = 0 := by
      let I : {I : Finset (Fin 3) // I.card = 2} := ⟨{a, b}, Finset.card_pair (ne_of_lt hab)⟩
      have ha : a ∈ I.1 := Finset.mem_insert_self a {b}
      have hb : b ∈ I.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have heval (x : SubsysIdx (QubitSubsys 3) I.1) (c : Fin 2) :
          (if x ⟨a, ha⟩ = c then 1 else 0) * ghz3OneEntry b (x ⟨b, hb⟩) c ω.1.1 -
            ghz3OneEntry a (x ⟨a, ha⟩) c ω.1.1 * (if x ⟨b, hb⟩ = c then 1 else 0) = 0 := by
        rw [← gnsDiff_ghz3Rho_one_pair_apply_const ω.1 hab I rfl x c, hd0]; rfl
      have e00 := heval (fun _ ↦ 0) 0; have e01 := heval (fun k ↦ if k.1 = a then 0 else 1) 0
      have e10 := heval (fun k ↦ if k.1 = a then 1 else 0) 0; have f11 := heval (fun _ ↦ 1) 1
      have f10 := heval (fun k ↦ if k.1 = a then 1 else 0) 1
      have f01 := heval (fun k ↦ if k.1 = a then 0 else 1) 1
      simp only [(ne_of_lt hab).symm, ↓reduceIte, Fin.zero_ne_one, (Fin.zero_ne_one).symm,
        one_mul, zero_mul, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero,
        sub_eq_zero] at e00 e01 e10 f11 f10 f01
      exact ⟨e00, f11, f01, e10, f10, e01⟩
    obtain ⟨h10_00, h10_11, h0_01, h0_10, h1_01, h1_10⟩ := hpair (by decide : (0 : Fin 3) < 1)
    obtain ⟨h20_00, h20_11, _, _, h2_01, h2_10⟩ := hpair (by decide : (0 : Fin 3) < 2)
    apply Subtype.ext; ext ⟨I, hI⟩ x y; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
    rcases ghz3_subsysIdx_singleton_cases x with rfl | rfl <;>
      rcases ghz3_subsysIdx_singleton_cases y with rfl | rfl <;> fin_cases i <;>
      simpa [ghz3OneEntry] using by
        first | exact h0_00 | exact h0_11 | exact h10_00.trans h0_00 |
          exact h10_11.trans h0_11 | exact h20_00.trans h0_00 | exact h20_11.trans h0_11 |
          assumption
  have hGinj : Function.Injective G := fun p₁ p₂ hp ↦ by
    have h01 : ((fun _ : ({0} : Finset (Fin 3)) ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
      Fin.zero_ne_one (congrFun h ⟨0, Finset.mem_singleton_self 0⟩)
    have hFG (p : ℂ × ℂ) : F (G p) = p := by
      ext <;> simp [F, G, mkDiag, ghz3OneEntry, h01.symm]
    rw [← hFG p₁, ← hFG p₂, hp]
  have hle1 := LinearMap.finrank_le_finrank_of_injective hFinj
  have hle2 := LinearMap.finrank_le_finrank_of_injective hGinj
  rw [Module.finrank_prod, Module.finrank_self] at hle1 hle2; omega
private lemma finrank_gnsCohomology_ghz3Rho_add (k : ℕ) :
    Module.finrank ℂ (GnsCohomology ghz3Rho k) +
      Module.finrank ℂ (GnsExactFormSubmodule ghz3Rho k) =
    Module.finrank ℂ (GnsClosedFormSubmodule ghz3Rho k) := by
  have hq := Submodule.finrank_quotient_add_finrank
    ((GnsExactFormSubmodule ghz3Rho k).comap (GnsClosedFormSubmodule ghz3Rho k).subtype)
  have hmap : ((GnsExactFormSubmodule ghz3Rho k).comap
      (GnsClosedFormSubmodule ghz3Rho k).subtype).map
      (GnsClosedFormSubmodule ghz3Rho k).subtype = GnsExactFormSubmodule ghz3Rho k :=
    Submodule.map_comap_eq_of_le (by
      rw [Submodule.range_subtype]
      exact gns_exact_le_closed (posSemidef_pureDensityMatrix tripartiteGHZState) k)
  rw [← Submodule.finrank_map_subtype_eq, hmap] at hq; exact hq
private lemma le_finrank_gnsForm_ghz3Rho_two : 24 ≤ Module.finrank ℂ (GnsForm ghz3Rho 2) := by
  let V := ∀ I : {I : Finset (Fin 3) // I.card = 2},
    (SubsysIdx (QubitSubsys 3) I.1 → ℂ) × (SubsysIdx (QubitSubsys 3) I.1 → ℂ)
  let projTwo : GnsForm ghz3Rho 2 →ₗ[ℂ] V :=
    { toFun := fun ω I ↦ (fun x ↦ ω.1 I x (fun _ ↦ 0), fun x ↦ ω.1 I x (fun _ ↦ 1))
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let rawTwo (f : V) : RawFormTuple (QubitSubsys 3) 2 := fun I ↦ Matrix.of fun x y ↦
    if y = (fun _ ↦ 0) then (f I).1 x else if y = (fun _ ↦ 1) then (f I).2 x else 0
  let liftTwo : V →ₗ[ℂ] GnsForm ghz3Rho 2 :=
    { toFun := fun f ↦
        ⟨fun I ↦ gnsRestrictOp (reducedDensity ghz3Rho I.1) (rawTwo f I),
         fun _ ↦ gnsRestrictOp_idem _ _⟩
      map_add' := fun f₁ f₂ ↦ by
        apply GnsForm.ext; intro I
        simp only [Submodule.coe_add, Pi.add_apply, ← gnsRestrictOp_add]; congr 1
        obtain ⟨a, _, _, hIab⟩ := Finset.card_eq_two.mp I.2
        have h01 : ((fun _ : I.1 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
          Fin.zero_ne_one (congrFun h ⟨a, hIab ▸ Finset.mem_insert_self a _⟩)
        ext x y; simp only [rawTwo, Matrix.add_apply, Matrix.of_apply]
        by_cases h0 : y = (fun _ ↦ 0)
        · subst h0; simp; rfl
        · by_cases h1 : y = (fun _ ↦ 1)
          · subst h1; simp [h01.symm]; rfl
          · simp [h0, h1]
      map_smul' := fun c f ↦ by
        apply GnsForm.ext; intro I
        simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, ← gnsRestrictOp_smul]; congr 1
        obtain ⟨a, _, _, hIab⟩ := Finset.card_eq_two.mp I.2
        have h01 : ((fun _ : I.1 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
          Fin.zero_ne_one (congrFun h ⟨a, hIab ▸ Finset.mem_insert_self a _⟩)
        ext x y; simp only [rawTwo, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        by_cases h0 : y = (fun _ ↦ 0)
        · subst h0; simp; rfl
        · by_cases h1 : y = (fun _ ↦ 1)
          · subst h1; simp [h01.symm]; rfl
          · simp [h0, h1] }
  have hinj : Function.Injective liftTwo := fun f₁ f₂ hf ↦ by
    have hsec (f : V) : projTwo (liftTwo f) = f := by
      funext I; obtain ⟨a, b, _, hIab⟩ := Finset.card_eq_two.mp I.2
      have h01 : ((fun _ : I.1 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
        Fin.zero_ne_one (congrFun h ⟨a, hIab ▸ Finset.mem_insert_self a {b}⟩)
      have hcol (c : Fin 2) (x : SubsysIdx (QubitSubsys 3) I.1) :
          (liftTwo f).1 I x (fun _ ↦ c) = rawTwo f I x (fun _ ↦ c) := by
        change gnsRestrictOp (reducedDensity ghz3Rho I.1) (rawTwo f I) x (fun _ ↦ c) = _
        rw [gnsRestrictOp_reducedDensity_eq ghz3Rho, Matrix.mul_apply]
        simp_rw [reducedSupportProj_ghz3Rho_card_two_apply_const]
        rw [Finset.sum_eq_single_of_mem (fun _ ↦ c) (Finset.mem_univ _) fun z _ hz ↦ by simp [hz]]
        simp
      refine Prod.ext (funext fun x ↦ ?_) (funext fun x ↦ ?_)
      · change (liftTwo f).1 I x (fun _ ↦ 0) = (f I).1 x; rw [hcol 0 x]; simp [rawTwo]
      · change (liftTwo f).1 I x (fun _ ↦ 1) = (f I).2 x; rw [hcol 1 x]; simp [rawTwo, h01.symm]
    rw [← hsec f₁, ← hsec f₂, hf]
  have hterm (I : {I : Finset (Fin 3) // I.card = 2}) :
      Module.finrank ℂ ((SubsysIdx (QubitSubsys 3) I.1 → ℂ) ×
        (SubsysIdx (QubitSubsys 3) I.1 → ℂ)) = 8 := by
    rw [Module.finrank_prod, Module.finrank_pi]; simp [Fintype.card_pi, I.2]
  have hV : Module.finrank ℂ V = 24 := by
    dsimp only [V]; rw [Module.finrank_pi_fintype]; simp [hterm, ghz3_card_subsets 2]
  rw [← hV]; exact LinearMap.finrank_le_finrank_of_injective hinj
private lemma finrank_gnsForm_ghz3Rho_three_le : Module.finrank ℂ (GnsForm ghz3Rho 3) ≤ 8 := by
  let U : {I : Finset (Fin 3) // I.card = 3} := ⟨Finset.univ, by simp⟩
  let evalTop : GnsForm ghz3Rho 3 →ₗ[ℂ] (SubsysIdx (QubitSubsys 3) Finset.univ → ℂ) :=
    { toFun := fun ω x ↦ ω.1 U x (fun _ ↦ 0), map_add' := fun _ _ ↦ rfl, map_smul' :=
      fun _ _ ↦ rfl }
  have hinj : Function.Injective evalTop := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro ω hω; rw [Submodule.mem_bot]
    have hev : ∀ x, ω.1 U x (fun _ ↦ 0) = 0 := fun x ↦ congrFun (LinearMap.mem_ker.mp hω) x
    let ψU : SubsysState (QubitSubsys 3) Finset.univ :=
      fun u ↦ tripartiteGHZState (fullIdxEquivSubsysUniv.symm u)
    have hψU_norm : IsNormalizedState ψU := by
      rw [isNormalizedState_iff_dotProduct]; dsimp only [dotProduct, Pi.star_apply, ψU]
      rw [Equiv.sum_comp fullIdxEquivSubsysUniv.symm
        (fun w ↦ star (tripartiteGHZState w) * tripartiteGHZState w)]
      exact isNormalizedState_iff_dotProduct.mp isNormalizedState_tripartiteGHZState
    have hsU : reducedSupportProj ghz3Rho Finset.univ = pureDensityMatrix ψU := by
      have hρU : reducedDensity ghz3Rho Finset.univ = pureDensityMatrix ψU := by
        rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose]; ext x y
        let z₀ : SubsysIdx (QubitSubsys 3) (Finset.univ : Finset (Fin 3))ᶜ :=
          fun i ↦ (Finset.mem_compl.mp i.2 (Finset.mem_univ i.1)).elim
        rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem z₀ (Finset.mem_univ _)
            (fun z _ hz ↦ (hz (funext fun i ↦
              (Finset.mem_compl.mp i.2 (Finset.mem_univ i.1)).elim)).elim),
          conjTranspose_apply, stateCutMatrix_apply, stateCutMatrix_apply, pureDensityMatrix_apply]
        have hsplit (u : SubsysIdx (QubitSubsys 3) Finset.univ) :
            (subsysSplit (Finset.univ : Finset (Fin 3))).symm (u, z₀) =
              fullIdxEquivSubsysUniv.symm u := by
          funext j; simp only [subsysSplit_symm_apply, Finset.mem_univ, ↓reduceDIte]; rfl
        rw [hsplit x, hsplit y]
      rw [reducedSupportProj_def, hρU, hψU_norm.supportProj_pureDensityMatrix]
    have hmul : ∀ x y, ω.1 U x y = (∑ z, ω.1 U x z * ψU z) * star (ψU y) := by
      intro x y
      have h1 : (ω.1 U * reducedSupportProj ghz3Rho Finset.univ) x y = ω.1 U x y :=
        congrArg (fun M : SubsysOp (QubitSubsys 3) Finset.univ ↦ M x y) (ω.2 U)
      rw [hsU, Matrix.mul_apply] at h1
      simp only [pureDensityMatrix_apply, ← mul_assoc, ← Finset.sum_mul] at h1; exact h1.symm
    have hψU0 : star (ψU (fun _ ↦ 0)) ≠ 0 := by
      have h0 : ψU (fun _ ↦ 0) = ((Real.sqrt 2 : ℂ))⁻¹ := by
        dsimp only [ψU]
        rw [tripartiteGHZState_apply, ghzState_apply, ketAllZero_apply, ketAllOne_apply]
        have h1 : (fullIdxEquivSubsysUniv (α := QubitSubsys 3)).symm (fun _ ↦ 0) =
            fun _ ↦ 0 := rfl
        have h01 : ((fun _ : Fin 3 ↦ (0 : Fin 2)) ≠ fun _ ↦ 1) := fun h ↦
          Fin.zero_ne_one (congrFun h 0)
        simp [h1, h01]
      rw [h0]; simp [Real.sqrt_eq_zero]
    have hrow : ∀ x, ∑ z, ω.1 U x z * ψU z = 0 := by
      intro x; have h0 := hmul x (fun _ ↦ 0); rw [hev x] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_right hψU0
    apply GnsForm.ext; intro I; ext x y
    obtain rfl : I = U :=
      Subtype.ext (Finset.eq_univ_of_card I.1 (I.2.trans (Fintype.card_fin 3).symm))
    rw [hmul x y, hrow x, zero_mul, ZeroMemClass.coe_zero, Pi.zero_apply, Matrix.zero_apply]
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_pi] at hle; simpa using hle
/-- **Failure of Poincaré Polynomial Symmetry for the GNS Cochain Complex**: for the normalized
tripartite GHZ state $\ket{\mathrm{GHZ}_3}$ ($n = 3$), the GNS cohomology dimensions satisfy
$\dim_{\mathbb{C}} H_{\mathrm{GNS}}^1(\rho) = 1$ and
$\dim_{\mathbb{C}} H_{\mathrm{GNS}}^2(\rho) \ge 6$, so the constant and linear coefficients of
`gnsPoincarePolynomial` disagree ($P_{\mathrm{GNS}, 1}(0) \ne P_{\mathrm{GNS}, 1}(1)$). -/
theorem exists_gnsPoincarePolynomial_not_symm :
    Module.finrank ℂ (GnsCohomology (pureDensityMatrix tripartiteGHZState) 1) = 1 ∧
    6 ≤ Module.finrank ℂ (GnsCohomology (pureDensityMatrix tripartiteGHZState) 2) ∧
    (gnsPoincarePolynomial (pureDensityMatrix tripartiteGHZState)).coeff 0 ≠
      (gnsPoincarePolynomial (pureDensityMatrix tripartiteGHZState)).coeff (3 - 2 - 0) := by
  have h1 : Module.finrank ℂ (GnsCohomology ghz3Rho 1) = 1 := by
    have hq := finrank_gnsCohomology_ghz3Rho_add 1
    rw [finrank_gnsExactFormSubmodule_ghz3Rho_one,
      finrank_gnsClosedFormSubmodule_ghz3Rho_one] at hq; omega
  have hex2 : Module.finrank ℂ (GnsExactFormSubmodule ghz3Rho 2) = 10 := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (gnsDiff ghz3Rho 1)
    rw [← gnsExactFormSubmodule_succ, ← gnsClosedFormSubmodule_def,
      finrank_gnsClosedFormSubmodule_ghz3Rho_one, finrank_gnsForm_ghz3Rho_one] at hrank
    change Module.finrank ℂ (GnsExactFormSubmodule ghz3Rho (1 + 1)) = 10
    omega
  have hker2 : 16 ≤ Module.finrank ℂ (GnsClosedFormSubmodule ghz3Rho 2) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker (gnsDiff ghz3Rho 2)
    have hran_le : Module.finrank ℂ (LinearMap.range (gnsDiff ghz3Rho 2)) ≤ 8 :=
      (Submodule.finrank_le _).trans finrank_gnsForm_ghz3Rho_three_le
    have h24 := le_finrank_gnsForm_ghz3Rho_two
    rw [← gnsClosedFormSubmodule_def] at hrank; omega
  have h2 : 6 ≤ Module.finrank ℂ (GnsCohomology ghz3Rho 2) := by
    have hq := finrank_gnsCohomology_ghz3Rho_add 2; rw [hex2] at hq; omega
  refine ⟨h1, h2, ?_⟩
  have h320 : 3 - 2 - 0 = 1 := rfl
  rw [h320, coeff_gnsPoincarePolynomial, coeff_gnsPoincarePolynomial]
  simp only [Nat.reduceLeDiff, (by decide : 1 ≤ 3 - 2), zero_le, and_self, ↓reduceIte]
  change Module.finrank ℂ (GnsCohomology ghz3Rho 1) ≠ Module.finrank ℂ (GnsCohomology ghz3Rho 2)
  omega
end GnsRestriction

end Papers.arxiv_2410_12529
