module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia Cardona-Tobón, Anja Sturm, Jan M. Swart, "A min-max random game on a graph that is not a
tree", arXiv:2409.02660v1, https://arxiv.org/abs/2409.02660v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2409_02660.CellularAutomaton
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.InfinitePi

/-!
# Column-Law Dynamics, Independent Columns, and Density Bounds

Formalizes the column-law operator theory of Section 2.7 of Cardona-Tobón–Sturm–Swart
(`arXiv:2409.02660`):

1. **Column-law operators and stationarity** (`shiftCol`, `stationaryMeasures`,
   `isClosed_stationaryMeasures`, `phiA`, `phib`, `colMapA`, `colMapb`, `colMapF`, `colMapFHat`):
   weak continuity and invariance of $\mathcal{S} \subseteq \mathcal{M}$ (Lemma `L:Fiprop`).
2. **Independent-columns theorem** (`caAb_cols_iIndepFun_and_hasLaw`,
   `caAbHat_cols_iIndepFun_and_hasLaw`, Lemma `L:column`): columns remain mutually independent
   with common law $\mathcal{F}^n(\mu)$ (resp. $\widehat{\mathcal{F}}^n(\mu)$) at time $2n$.
3. **Density contraction** (`meanCol`, `meanCol_colMapF_le`, `meanCol_colMapFHat_le`, Lemma
   `L:nul`): $\langle \mathcal{F}(\mu) \rangle \le 4 \langle \mu \rangle^2$ and
   $\langle \widehat{\mathcal{F}}(\mu) \rangle \le 2 \langle \mu \rangle^2$ for
   $\mu \in \mathcal{S}$.

## Main declarations

- `Papers.arxiv_2409_02660.shiftCol`, `Papers.arxiv_2409_02660.stationaryMeasures`,
  `Papers.arxiv_2409_02660.isClosed_stationaryMeasures`
- `Papers.arxiv_2409_02660.colMapA`, `Papers.arxiv_2409_02660.colMapb`,
  `Papers.arxiv_2409_02660.colMapF`, `Papers.arxiv_2409_02660.colMapFHat`
- `Papers.arxiv_2409_02660.continuous_colMapF`, `Papers.arxiv_2409_02660.continuous_colMapFHat`,
  `Papers.arxiv_2409_02660.colMapF_mem_stationaryMeasures`,
  `Papers.arxiv_2409_02660.colMapFHat_mem_stationaryMeasures` (Lemma `L:Fiprop`)
- `Papers.arxiv_2409_02660.caAb_cols_iIndepFun_and_hasLaw`,
  `Papers.arxiv_2409_02660.caAbHat_cols_iIndepFun_and_hasLaw` (Lemma `L:column`)
- `Papers.arxiv_2409_02660.meanCol`, `Papers.arxiv_2409_02660.meanCol_colMapF_le`,
  `Papers.arxiv_2409_02660.meanCol_colMapFHat_le` (Lemma `L:nul`)

## Source correspondence

- `minmax.tex` §2.7 (`\eqref{MiSi}`, `\eqref{Fi}`, `\eqref{FAbbd}`).

## Formalization Notes

None in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2409_02660

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### Column-Law Space, Stationarity, and Continuity (Lemma `L:Fiprop`) -/

section ColumnDynamics

/-- Left shift on infinite binary columns $S = \{0, 1\}^{\mathbb{N}}$. -/
def shiftCol (y : ℕ → Bool) : ℕ → Bool := fun k ↦ y (k + 1)

lemma shiftCol_def (y : ℕ → Bool) (k : ℕ) : shiftCol y k = y (k + 1) := rfl

lemma continuous_shiftCol : Continuous shiftCol :=
  continuous_pi fun k ↦ continuous_apply (k + 1)

lemma measurable_shiftCol : Measurable shiftCol :=
  continuous_shiftCol.measurable

/-- Set $\mathcal{S} \subseteq \mathcal{M}$ (`\eqref{MiSi}`) of shift-stationary probability
measures on $\{0, 1\}^{\mathbb{N}}$. -/
def stationaryMeasures : Set (ProbabilityMeasure (ℕ → Bool)) :=
  {μ | μ.map shiftCol = μ}

lemma stationaryMeasures_def :
    stationaryMeasures = {μ : ProbabilityMeasure (ℕ → Bool) | μ.map shiftCol = μ} := rfl

@[simp, grind =] lemma mem_stationaryMeasures_iff {μ : ProbabilityMeasure (ℕ → Bool)} :
    μ ∈ stationaryMeasures ↔ μ.map shiftCol = μ := Iff.rfl

/-- `stationaryMeasures` ($\mathcal{S}$) is a closed subset of $\mathcal{M}$
(`ProbabilityMeasure (ℕ → Bool)`). -/
theorem isClosed_stationaryMeasures : IsClosed stationaryMeasures :=
  isClosed_eq (ProbabilityMeasure.continuous_map continuous_shiftCol) continuous_id

/-- Pointwise conjunction $\Phi_{\rm A}(y, z)(k) = y(k) \wedge z(k)$ (`minmax.tex` L1326). -/
def phiA (p : (ℕ → Bool) × (ℕ → Bool)) : ℕ → Bool := fun k ↦ p.1 k && p.2 k

/-- Adjacent disjunction $\Phi_{\rm b}(y)(k) = y(k) \vee y(k + 1)$ (`minmax.tex` L1328). -/
def phib (y : ℕ → Bool) : ℕ → Bool := fun k ↦ y k || y (k + 1)

lemma phiA_def (y z : ℕ → Bool) (k : ℕ) : phiA (y, z) k = (y k && z k) := rfl
lemma phib_def (y : ℕ → Bool) (k : ℕ) : phib y k = (y k || y (k + 1)) := rfl

lemma continuous_phiA : Continuous phiA := by
  refine continuous_pi fun k ↦ ?_
  have hAnd : Continuous (fun b : Bool × Bool ↦ b.1 && b.2) := continuous_of_discreteTopology
  change Continuous ((fun b : Bool × Bool ↦ b.1 && b.2) ∘
    fun a : (ℕ → Bool) × (ℕ → Bool) ↦ (a.1 k, a.2 k))
  exact hAnd.comp
    (((continuous_apply k).comp continuous_fst).prodMk ((continuous_apply k).comp continuous_snd))

lemma continuous_phib : Continuous phib := by
  refine continuous_pi fun k ↦ ?_
  have hOr : Continuous (fun b : Bool × Bool ↦ b.1 || b.2) := continuous_of_discreteTopology
  change Continuous ((fun b : Bool × Bool ↦ b.1 || b.2) ∘ fun a : ℕ → Bool ↦ (a k, a (k + 1)))
  exact hOr.comp ((continuous_apply k).prodMk (continuous_apply (k + 1)))

lemma measurable_phiA : Measurable phiA := continuous_phiA.measurable
lemma measurable_phib : Measurable phib := continuous_phib.measurable

lemma phiA_shiftCol (y z : ℕ → Bool) :
    shiftCol (phiA (y, z)) = phiA (shiftCol y, shiftCol z) := rfl

lemma phib_shiftCol (y : ℕ → Bool) :
    shiftCol (phib y) = phib (shiftCol y) := rfl

/-- Column-law update $\mathcal{F}_{\rm A}(\mu)$ (`minmax.tex` L1332): law of
$\Phi_{\rm A}(Y, Z)$ for $Y, Z \sim \mu$ independent. -/
def colMapA (μ : ProbabilityMeasure (ℕ → Bool)) : ProbabilityMeasure (ℕ → Bool) :=
  (μ.prod μ).map phiA

/-- Column-law update $\mathcal{F}_{\rm b}(\mu)$ (`minmax.tex` L1334): law of $\Phi_{\rm b}(Y)$
for $Y \sim \mu$. -/
def colMapb (μ : ProbabilityMeasure (ℕ → Bool)) : ProbabilityMeasure (ℕ → Bool) :=
  μ.map phib

/-- Composite column-law map $\mathcal{F} = \mathcal{F}_{\rm A} \circ \mathcal{F}_{\rm b}$
(`\eqref{Fi}`). -/
def colMapF (μ : ProbabilityMeasure (ℕ → Bool)) : ProbabilityMeasure (ℕ → Bool) :=
  colMapA (colMapb μ)

/-- Composite column-law map $\widehat{\mathcal{F}} = \mathcal{F}_{\rm b} \circ
\mathcal{F}_{\rm A}$ (`\eqref{Fi}`). -/
def colMapFHat (μ : ProbabilityMeasure (ℕ → Bool)) : ProbabilityMeasure (ℕ → Bool) :=
  colMapb (colMapA μ)

lemma colMapA_def (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapA μ = (μ.prod μ).map phiA := rfl

lemma colMapb_def (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapb μ = μ.map phib := rfl

lemma colMapF_def (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapF μ = colMapA (colMapb μ) := rfl

lemma colMapFHat_def (μ : ProbabilityMeasure (ℕ → Bool)) :
    colMapFHat μ = colMapb (colMapA μ) := rfl

/-- **Properties of the column maps** (`minmax.tex`, Lemma `L:Fiprop`, continuity):
$\mathcal{F}_{\rm A}, \mathcal{F}_{\rm b}, \mathcal{F}, \widehat{\mathcal{F}}$ are continuous
on $\mathcal{M}$ equipped with the topology of weak convergence. -/
theorem continuous_colMapA : Continuous colMapA :=
  (ProbabilityMeasure.continuous_map continuous_phiA).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))

/-- Continuity of $\mathcal{F}_{\rm b}$ on $\mathcal{M}$ (`L:Fiprop`). -/
theorem continuous_colMapb : Continuous colMapb :=
  ProbabilityMeasure.continuous_map continuous_phib

/-- Continuity of $\mathcal{F}$ on $\mathcal{M}$ (`L:Fiprop`). -/
theorem continuous_colMapF : Continuous colMapF :=
  continuous_colMapA.comp continuous_colMapb

/-- Continuity of $\widehat{\mathcal{F}}$ on $\mathcal{M}$ (`L:Fiprop`). -/
theorem continuous_colMapFHat : Continuous colMapFHat :=
  continuous_colMapb.comp continuous_colMapA

/-- Stationarity preservation by $\mathcal{F}_{\rm A}$ (`L:Fiprop`). -/
theorem colMapA_mem_stationaryMeasures {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) : colMapA μ ∈ stationaryMeasures := by
  rw [mem_stationaryMeasures_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff] at hμ ⊢
  simp only [colMapA, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_shiftCol measurable_phiA,
    show shiftCol ∘ phiA = phiA ∘ Prod.map shiftCol shiftCol from rfl,
    ← Measure.map_map measurable_phiA (measurable_shiftCol.prodMap measurable_shiftCol)]
  congr 1
  rw [ProbabilityMeasure.toMeasure_prod,
    ← Measure.map_prod_map _ _ measurable_shiftCol measurable_shiftCol]
  have hMap : (μ : Measure (ℕ → Bool)).map shiftCol = μ := by
    simpa only [ProbabilityMeasure.toMeasure_map] using hμ
  rw [hMap]

/-- Stationarity preservation by $\mathcal{F}_{\rm b}$ (`L:Fiprop`). -/
theorem colMapb_mem_stationaryMeasures {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) : colMapb μ ∈ stationaryMeasures := by
  rw [mem_stationaryMeasures_iff, ← ProbabilityMeasure.toMeasure_injective.eq_iff] at hμ ⊢
  simp only [colMapb, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map measurable_shiftCol measurable_phib,
    show shiftCol ∘ phib = phib ∘ shiftCol from rfl,
    ← Measure.map_map measurable_phib measurable_shiftCol]
  have hMap : (μ : Measure (ℕ → Bool)).map shiftCol = μ := by
    simpa only [ProbabilityMeasure.toMeasure_map] using hμ
  rw [hMap]

/-- Stationarity preservation by $\mathcal{F}$ (`L:Fiprop`). -/
theorem colMapF_mem_stationaryMeasures {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) : colMapF μ ∈ stationaryMeasures :=
  colMapA_mem_stationaryMeasures (colMapb_mem_stationaryMeasures hμ)

/-- Stationarity preservation by $\widehat{\mathcal{F}}$ (`L:Fiprop`). -/
theorem colMapFHat_mem_stationaryMeasures {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) : colMapFHat μ ∈ stationaryMeasures :=
  colMapb_mem_stationaryMeasures (colMapA_mem_stationaryMeasures hμ)

lemma colMapF_iterate_mem_stationaryMeasures {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) (n : ℕ) : colMapF^[n] μ ∈ stationaryMeasures := by
  induction n with
  | zero => exact hμ
  | succ k ih => rw [Function.iterate_succ_apply']; exact colMapF_mem_stationaryMeasures ih

lemma colMapFHat_iterate_mem_stationaryMeasures {μ : ProbabilityMeasure (ℕ → Bool)}
    (hμ : μ ∈ stationaryMeasures) (n : ℕ) : colMapFHat^[n] μ ∈ stationaryMeasures := by
  induction n with
  | zero => exact hμ
  | succ k ih => rw [Function.iterate_succ_apply']; exact colMapFHat_mem_stationaryMeasures ih

end ColumnDynamics

/-! ### Lemma `L:column`: Law of the Columns -/

section ColumnLaw

private def pairNatEquiv : (Σ _ : ℕ, Fin 2) ≃ ℕ where
  toFun p := 2 * p.1 + p.2.1
  invFun n := ⟨n / 2, ⟨n % 2, Nat.mod_lt n (by norm_num)⟩⟩
  left_inv p := by
    rcases p with ⟨i, ⟨k, hk⟩⟩
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · simp; omega
  right_inv n := by
    have := Nat.div_add_mod n 2
    dsimp
    omega

private lemma pairNatEquiv_apply (i : ℕ) (k : Fin 2) : pairNatEquiv ⟨i, k⟩ = 2 * i + k.1 := rfl

private lemma cols_stepb_iIndepFun_and_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → (ℕ → Bool)} {ν : ProbabilityMeasure (ℕ → Bool)}
    (hIndep : iIndepFun Y P) (hLaw : ∀ i : ℕ, HasLaw (Y i) (ν : Measure (ℕ → Bool)) P) :
    iIndepFun (fun i ω ↦ phib (Y i ω)) P ∧
      ∀ i : ℕ, HasLaw (fun ω ↦ phib (Y i ω)) (colMapb ν : Measure (ℕ → Bool)) P := by
  refine ⟨hIndep.comp (fun _ ↦ phib) (fun _ ↦ measurable_phib), fun i ↦ ?_⟩
  refine ⟨measurable_phib.comp_aemeasurable (hLaw i).aemeasurable, ?_⟩
  change P.map (phib ∘ Y i) = _
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_phib.aemeasurable (hLaw i).aemeasurable,
    (hLaw i).map_eq]
  rfl

private lemma cols_stepA_iIndepFun_and_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → (ℕ → Bool)} {ν : ProbabilityMeasure (ℕ → Bool)}
    (hIndep : iIndepFun Y P) (hLaw : ∀ i : ℕ, HasLaw (Y i) (ν : Measure (ℕ → Bool)) P) :
    iIndepFun (fun i ω ↦ phiA (Y (2 * i) ω, Y (2 * i + 1) ω)) P ∧
      ∀ i : ℕ, HasLaw (fun ω ↦ phiA (Y (2 * i) ω, Y (2 * i + 1) ω))
        (colMapA ν : Measure (ℕ → Bool)) P := by
  have hMeasY : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hLaw i).aemeasurable
  let Z : (Σ _ : ℕ, Fin 2) → Ω → (ℕ → Bool) := fun p ω ↦ Y (pairNatEquiv p) ω
  have hIndZ : iIndepFun Z P := hIndep.precomp pairNatEquiv.injective
  have hMeasZ : ∀ p, AEMeasurable (Z p) P := fun p ↦ hMeasY (pairNatEquiv p)
  let W : ℕ → Ω → (Fin 2 → (ℕ → Bool)) := fun i ω k ↦ Y (2 * i + k.1) ω
  have hW_meas : ∀ i, AEMeasurable (W i) P := fun i ↦
    aemeasurable_pi_iff.mpr fun k ↦ hMeasY (2 * i + k.1)
  have hMapPair : P.map (fun ω p ↦ Z p ω) =
      Measure.infinitePi (fun _ ↦ (ν : Measure (ℕ → Bool))) := by
    rw [hIndZ.map_fun_eq_infinitePi_map₀ (aemeasurable_pi_iff.mpr hMeasZ)]
    exact congrArg Measure.infinitePi (funext fun p ↦ (hLaw (pairNatEquiv p)).map_eq)
  have hCurry : (MeasurableEquiv.piCurry (fun _ : ℕ ↦ fun _ : Fin 2 ↦ (ℕ → Bool))) ∘
      (fun ω p ↦ Z p ω) = fun ω i ↦ W i ω := by
    ext ω i k; rfl
  have hMapW : P.map (fun ω i ↦ W i ω) =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.infinitePi (fun _ : Fin 2 ↦
        (ν : Measure (ℕ → Bool)))) := by
    rw [← hCurry, ← AEMeasurable.map_map_of_aemeasurable
      (MeasurableEquiv.measurable _).aemeasurable (aemeasurable_pi_iff.mpr hMeasZ),
      hMapPair]
    exact Measure.infinitePi_map_piCurry (fun (_ : ℕ) (_ : Fin 2) ↦ (ν : Measure (ℕ → Bool)))
  have hLawW : ∀ i : ℕ, P.map (W i) = Measure.infinitePi (fun _ : Fin 2 ↦
      (ν : Measure (ℕ → Bool))) := fun i ↦ by
    have hev : W i = (fun f : ℕ → (Fin 2 → (ℕ → Bool)) ↦ f i) ∘ (fun ω j ↦ W j ω) := rfl
    rw [hev, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      (aemeasurable_pi_iff.mpr hW_meas), hMapW, Measure.infinitePi_map_eval]
  have hIndW : iIndepFun W P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' hW_meas, hMapW]
    exact congrArg Measure.infinitePi (funext fun i ↦ (hLawW i).symm)
  let pick : (Fin 2 → (ℕ → Bool)) → (ℕ → Bool) := fun u ↦ phiA (u 0, u 1)
  have hPick : Measurable pick :=
    measurable_phiA.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  refine ⟨?_, fun i ↦ ?_⟩
  · have hC := hIndW.comp (fun _ ↦ pick) (fun _ ↦ hPick)
    exact hC.congr fun i ↦ ae_of_all _ fun ω ↦ rfl
  · refine ⟨hPick.comp_aemeasurable (hW_meas i), ?_⟩
    have hPairInd : IndepFun (Y (2 * i)) (Y (2 * i + 1)) P := hIndep.indepFun (by omega)
    have hProdLaw : P.map (fun ω ↦ (Y (2 * i) ω, Y (2 * i + 1) ω)) = (ν.prod ν : Measure _) := by
      rw [hPairInd.map_prod_eq_prod_map_map (hMeasY (2 * i)) (hMeasY (2 * i + 1)),
        (hLaw (2 * i)).map_eq, (hLaw (2 * i + 1)).map_eq]
      rfl
    change P.map (phiA ∘ (fun ω ↦ (Y (2 * i) ω, Y (2 * i + 1) ω))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_phiA.aemeasurable
      ((hMeasY (2 * i)).prodMk (hMeasY (2 * i + 1))), hProdLaw]
    rfl

private lemma caAb_cols_at_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → (ℕ × ℕ → Bool)} {μ : ProbabilityMeasure (ℕ → Bool)}
    (hIndep : iIndepFun (fun i ω j ↦ X₀ ω (i, j)) P)
    (hLaw : ∀ i : ℕ, HasLaw (fun ω j ↦ X₀ ω (i, j)) (μ : Measure (ℕ → Bool)) P) :
    ∀ n : ℕ,
      iIndepFun (fun i ω j ↦ caAb (2 * n) (X₀ ω) (i, j)) P ∧
        (∀ i : ℕ, HasLaw (fun ω j ↦ caAb (2 * n) (X₀ ω) (i, j))
          (colMapF^[n] μ : Measure (ℕ → Bool)) P) := by
  intro n
  induction n with
  | zero => simpa [caAb_def] using ⟨hIndep, hLaw⟩
  | succ k ih =>
    have hOdd := cols_stepb_iIndepFun_and_hasLaw ih.1 ih.2
    have hEven := cols_stepA_iIndepFun_and_hasLaw hOdd.1 hOdd.2
    have h2k1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2k2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hEq : ∀ i ω, phiA (phib (fun j ↦ caAb (2 * k) (X₀ ω) (2 * i, j)),
        phib (fun j ↦ caAb (2 * k) (X₀ ω) (2 * i + 1, j))) =
        fun j ↦ caAb (2 * (k + 1)) (X₀ ω) (i, j) := fun i ω ↦ by
      ext j
      simp only [phiA, phib, caAb_def, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        caEvol_succ_even _ _ (2 * k + 1) h2k2, caEvol_succ_odd _ _ (2 * k) h2k1,
        stepA_def, stepb_def]
    refine ⟨?_, fun i ↦ ?_⟩
    · exact hEven.1.congr fun i ↦ ae_of_all _ fun ω ↦ hEq i ω
    · rw [Function.iterate_succ_apply']
      rw [show (fun ω j ↦ caAb (2 * (k + 1)) (X₀ ω) (i, j)) =
          fun ω ↦ phiA (phib (fun j ↦ caAb (2 * k) (X₀ ω) (2 * i, j)),
            phib (fun j ↦ caAb (2 * k) (X₀ ω) (2 * i + 1, j))) from
          funext fun ω ↦ (hEq i ω).symm]
      exact hEven.2 i

/-- **Law of the columns for $X^{\rm Ab}$** (`minmax.tex`, Lemma `L:column`): if the initial
columns `(X₀(i, ·))_{i ∈ ℕ}` are i.i.d. with common law $\mu$, then at every even time $2n$ the
columns `(X_{2n}(i, ·))_{i ∈ ℕ}` are i.i.d. with common law $\mathcal{F}^n(\mu)$. -/
theorem caAb_cols_iIndepFun_and_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → (ℕ × ℕ → Bool)} {μ : ProbabilityMeasure (ℕ → Bool)}
    (hIndep : iIndepFun (fun i ω j ↦ X₀ ω (i, j)) P)
    (hLaw : ∀ i : ℕ, HasLaw (fun ω j ↦ X₀ ω (i, j)) (μ : Measure (ℕ → Bool)) P) (n : ℕ) :
    iIndepFun (fun i ω j ↦ caAb (2 * n) (X₀ ω) (i, j)) P ∧
      (∀ i : ℕ, HasLaw (fun ω j ↦ caAb (2 * n) (X₀ ω) (i, j))
        (colMapF^[n] μ : Measure (ℕ → Bool)) P) :=
  caAb_cols_at_step hIndep hLaw n

/-- **Law of the columns for $\widehat{X}$** (`minmax.tex`, Lemma `L:column`): if the initial
columns `(X₀(i, ·))_{i ∈ ℕ}` are i.i.d. with common law $\mu$, then at every even time $2n$ the
columns `(\widehat{X}_{2n}(i, ·))_{i ∈ ℕ}` are i.i.d. with common law
$\widehat{\mathcal{F}}^n(\mu)$. -/
theorem caAbHat_cols_iIndepFun_and_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₀ : Ω → (ℕ × ℕ → Bool)} {μ : ProbabilityMeasure (ℕ → Bool)}
    (hIndep : iIndepFun (fun i ω j ↦ X₀ ω (i, j)) P)
    (hLaw : ∀ i : ℕ, HasLaw (fun ω j ↦ X₀ ω (i, j)) (μ : Measure (ℕ → Bool)) P) (n : ℕ) :
    iIndepFun (fun i ω j ↦ caAbHat (2 * n) (X₀ ω) (i, j)) P ∧
      (∀ i : ℕ, HasLaw (fun ω j ↦ caAbHat (2 * n) (X₀ ω) (i, j))
        (colMapFHat^[n] μ : Measure (ℕ → Bool)) P) := by
  induction n with
  | zero => simpa [caAbHat_def] using ⟨hIndep, hLaw⟩
  | succ k ih =>
    have hOdd := cols_stepA_iIndepFun_and_hasLaw ih.1 ih.2
    have hEven := cols_stepb_iIndepFun_and_hasLaw hOdd.1 hOdd.2
    have h2k1 : (2 * k + 1) % 2 ≠ 0 := by omega
    have h2k2 : (2 * k + 1 + 1) % 2 = 0 := by omega
    have hEq : ∀ i ω, phib (phiA (fun j ↦ caAbHat (2 * k) (X₀ ω) (2 * i, j),
        fun j ↦ caAbHat (2 * k) (X₀ ω) (2 * i + 1, j))) =
        fun j ↦ caAbHat (2 * (k + 1)) (X₀ ω) (i, j) := fun i ω ↦ by
      ext j
      simp only [phib, phiA, caAbHat_def, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        caEvol_succ_even _ _ (2 * k + 1) h2k2, caEvol_succ_odd _ _ (2 * k) h2k1,
        stepb_def, stepA_def]
    refine ⟨?_, fun i ↦ ?_⟩
    · exact hEven.1.congr fun i ↦ ae_of_all _ fun ω ↦ hEq i ω
    · rw [Function.iterate_succ_apply']
      rw [show (fun ω j ↦ caAbHat (2 * (k + 1)) (X₀ ω) (i, j)) =
          fun ω ↦ phib (phiA (fun j ↦ caAbHat (2 * k) (X₀ ω) (2 * i, j),
            fun j ↦ caAbHat (2 * k) (X₀ ω) (2 * i + 1, j))) from
          funext fun ω ↦ (hEq i ω).symm]
      exact hEven.2 i

end ColumnLaw

/-! ### Lemma `L:nul`: Density Bounds and Fixed Points -/

section Density

/-- Density $\langle \mu \rangle = \int y(0)\,\mu(\mathrm{d}y)$ of ones at coordinate `0` for
a column law $\mu \in \mathcal{M}$. -/
def meanCol (μ : ProbabilityMeasure (ℕ → Bool)) : ℝ :=
  (μ : Measure (ℕ → Bool)).real {y | y 0 = true}

lemma meanCol_def (μ : ProbabilityMeasure (ℕ → Bool)) :
    meanCol μ = (μ : Measure (ℕ → Bool)).real {y | y 0 = true} := rfl

lemma meanCol_nonneg (μ : ProbabilityMeasure (ℕ → Bool)) : 0 ≤ meanCol μ :=
  MeasureTheory.measureReal_nonneg

lemma meanCol_le_one (μ : ProbabilityMeasure (ℕ → Bool)) : meanCol μ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

lemma meanCol_eq_integral (μ : ProbabilityMeasure (ℕ → Bool)) :
    meanCol μ = ∫ y : ℕ → Bool, (if y 0 then (1 : ℝ) else 0) ∂(μ : Measure (ℕ → Bool)) := by
  have hMeas : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  have hInd : (fun y : ℕ → Bool ↦ if y 0 then (1 : ℝ) else 0) =
      ({y : ℕ → Bool | y 0 = true}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y; by_cases hy : y 0 = true <;> simp [hy]
  rw [meanCol_def, hInd, integral_indicator_const _ hMeas, smul_eq_mul, mul_one]

/-- Weak continuity of the coordinate-0 density $\mu \mapsto \langle \mu \rangle$ on
$\mathcal{M}$. -/
theorem continuous_meanCol : Continuous meanCol := by
  have hCont : Continuous (fun y : ℕ → Bool ↦ if y 0 then (1 : ℝ) else 0) :=
    Continuous.comp (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0))
      (continuous_apply 0)
  have hInt : Continuous (fun μ : ProbabilityMeasure (ℕ → Bool) ↦
      ∫ y, (⟨fun z ↦ if z 0 then (1 : ℝ) else 0, hCont⟩ : C(ℕ → Bool, ℝ)) y ∂μ) :=
    ProbabilityMeasure.continuous_integral_continuousMap _
  refine hInt.congr fun μ ↦ (meanCol_eq_integral μ).symm

/-- By shift-stationarity, $\langle \mu \rangle = \mu(\{y \mid y(k) = 1\})$ for every $k$. -/
lemma meanCol_eq_eval {μ : ProbabilityMeasure (ℕ → Bool)} (hμ : μ ∈ stationaryMeasures) (k : ℕ) :
    (μ : Measure (ℕ → Bool)).real {y | y k = true} = meanCol μ := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hMap : (μ : Measure (ℕ → Bool)).map shiftCol = μ :=
      congrArg ProbabilityMeasure.toMeasure (mem_stationaryMeasures_iff.mp hμ)
    have hPre : {y : ℕ → Bool | y (m + 1) = true} = shiftCol ⁻¹' {y : ℕ → Bool | y m = true} :=
      rfl
    have hMeasSet : MeasurableSet {y : ℕ → Bool | y m = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply m)
    rw [hPre, ← ih, MeasureTheory.measureReal_def,
      ← Measure.map_apply measurable_shiftCol hMeasSet, hMap, ← MeasureTheory.measureReal_def]

/-- Exact density under $\mathcal{F}_{\rm A}$ (`\eqref{FAbbd}`):
$\langle \mathcal{F}_{\rm A}(\mu) \rangle = \langle \mu \rangle^2$. -/
theorem meanCol_colMapA (μ : ProbabilityMeasure (ℕ → Bool)) :
    meanCol (colMapA μ) = meanCol μ ^ 2 := by
  have hPre : phiA ⁻¹' {y : ℕ → Bool | y 0 = true} =
      {y : ℕ → Bool | y 0 = true} ×ˢ {z : ℕ → Bool | z 0 = true} := by
    ext ⟨y, z⟩; simp [phiA]
  have hMeasSet : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  rw [meanCol_def, colMapA_def, ProbabilityMeasure.toMeasure_map, MeasureTheory.measureReal_def,
    Measure.map_apply measurable_phiA hMeasSet, hPre, ProbabilityMeasure.toMeasure_prod,
    Measure.prod_prod, ENNReal.toReal_mul, ← MeasureTheory.measureReal_def, ← meanCol_def, sq]

/-- Upper density bound under $\mathcal{F}_{\rm b}$ (`\eqref{FAbbd}`):
$\langle \mathcal{F}_{\rm b}(\mu) \rangle \le 2 \langle \mu \rangle$ for $\mu \in \mathcal{S}$. -/
theorem meanCol_colMapb_le {μ : ProbabilityMeasure (ℕ → Bool)} (hμ : μ ∈ stationaryMeasures) :
    meanCol (colMapb μ) ≤ 2 * meanCol μ := by
  have hPre : phib ⁻¹' {y : ℕ → Bool | y 0 = true} =
      {y : ℕ → Bool | y 0 = true} ∪ {y : ℕ → Bool | y 1 = true} := by
    ext y; simp [phib]
  have hMeasSet : MeasurableSet {y : ℕ → Bool | y 0 = true} :=
    (measurableSet_singleton true).preimage (measurable_pi_apply 0)
  rw [meanCol_def, colMapb_def, ProbabilityMeasure.toMeasure_map, MeasureTheory.measureReal_def,
    Measure.map_apply measurable_phib hMeasSet, hPre, ← MeasureTheory.measureReal_def]
  calc (μ : Measure (ℕ → Bool)).real ({y | y 0 = true} ∪ {y | y 1 = true})
      ≤ (μ : Measure (ℕ → Bool)).real {y | y 0 = true} +
          (μ : Measure (ℕ → Bool)).real {y | y 1 = true} := measureReal_union_le _ _
    _ = meanCol μ + meanCol μ := by rw [meanCol_eq_eval hμ 0, meanCol_eq_eval hμ 1]
    _ = 2 * meanCol μ := by ring

/-- **Upper bound on the density for $\mathcal{F}$** (`minmax.tex`, Lemma `L:nul`):
$\langle \mathcal{F}(\mu) \rangle \le 4 \langle \mu \rangle^2$ for all $\mu \in \mathcal{S}$. -/
theorem meanCol_colMapF_le {μ : ProbabilityMeasure (ℕ → Bool)} (hμ : μ ∈ stationaryMeasures) :
    meanCol (colMapF μ) ≤ 4 * meanCol μ ^ 2 := by
  rw [colMapF_def, meanCol_colMapA]
  have hNN : 0 ≤ meanCol (colMapb μ) := meanCol_nonneg _
  have hLe := meanCol_colMapb_le hμ
  calc meanCol (colMapb μ) ^ 2 ≤ (2 * meanCol μ) ^ 2 := by gcongr
    _ = 4 * meanCol μ ^ 2 := by ring

/-- **Upper bound on the density for $\widehat{\mathcal{F}}$** (`minmax.tex`, Lemma `L:nul`):
$\langle \widehat{\mathcal{F}}(\mu) \rangle \le 2 \langle \mu \rangle^2$ for all
$\mu \in \mathcal{S}$. -/
theorem meanCol_colMapFHat_le {μ : ProbabilityMeasure (ℕ → Bool)} (hμ : μ ∈ stationaryMeasures) :
    meanCol (colMapFHat μ) ≤ 2 * meanCol μ ^ 2 := by
  rw [colMapFHat_def]
  calc meanCol (colMapb (colMapA μ))
      ≤ 2 * meanCol (colMapA μ) := meanCol_colMapb_le (colMapA_mem_stationaryMeasures hμ)
    _ = 2 * meanCol μ ^ 2 := by rw [meanCol_colMapA]

end Density

end Papers.arxiv_2409_02660
