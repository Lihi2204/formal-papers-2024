module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.TropicalConvergence
public import Papers.arxiv_2408_08130.TropicalDistances

/-!
# Discrete Tropical Technologies, Free Disposal Hull, and Numerical Verification

Formalization of Subsections 5.3, 5.4, and 5.5 of Walter Briec, Stéphane Mussard, and Paola
Ravelojaona, *Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
Technologies* (`arXiv:2408.08130`, CC BY 4.0), in Lean under standard Lean axioms.

## Main declarations

- `natDataCast`, `natLattice`: embedding of $\mathbb{N}^{m+n}$-valued datasets and the integer
  orthant lattice $\mathbb{N}^m \times \mathbb{N}^n \subset \mathbb{R}^m \times \mathbb{R}^n$.
- `discreteTropVRSTechMax`, `discreteTropCRSTechMax`, `discreteTropVRSTechMin`,
  `discreteTropCRSTechMin`, `discreteFDHTech`: discrete production sets
  $Z_{\cdot}(A) = T_{\cdot}(A) \cap \mathbb{N}^{m+n}$.
- `transInput_tropVRSTechMax_nat`, `transOutput_tropVRSTechMax_nat`,
  `transInput_tropCRSTechMax_nat`, `transOutput_tropCRSTechMax_nat`,
  `transInput_tropVRSTechMin_nat`, `transOutput_tropVRSTechMin_nat`,
  `transInput_tropCRSTechMin_nat`, `transOutput_tropCRSTechMin_nat`,
  `transInput_fdhTech_nat`, `transOutput_fdhTech_nat`: integrality of input and output
  translation distance functions for all five technologies on integer datasets
  $A \subset \mathbb{N}^d$.
- `transInput_discreteTropVRSTechMax_eq`, `transInput_discreteTropCRSTechMax_eq`,
  `transOutput_discreteTropVRSTechMax_eq`, `transOutput_discreteTropCRSTechMax_eq`,
  `transInput_discreteTropVRSTechMin_eq`, `transInput_discreteTropCRSTechMin_eq`,
  `transOutput_discreteTropVRSTechMin_eq`, `transOutput_discreteTropCRSTechMin_eq`,
  `transInput_discreteFDHTech_eq`, `transOutput_discreteFDHTech_eq`: exact equality between
  continuous and discrete translation distance functions on integer datasets.
- `table1Data`, `table2_firm2_output_scores`, `table2_firm4_efficient`, `table2_firm7_efficient`:
  formal verification of the benchmark VRS and FDH efficiency scores from Subsection 5.5
  (Tables 1–2).
- `counterexample_quantized_output_sign`, `counterexample_quantized_crs_input_cap`,
  `counterexample_crs_homog_vs_trans`, `counterexample_conlim_origin`,
  `counterexample_interlim_unbounded`, `counterexample_vrs_convergence_neg_output`:
  compiling counterexamples witnessing the source discrepancies in §§4.2, 5.1, and 5.5.

## Source correspondence

- §5.3 (discrete tropical production sets & integrality): `discreteTropVRSTechMax`,
  `discreteTropCRSTechMax`, `discreteTropVRSTechMin`, `discreteTropCRSTechMin`,
  `transInput_tropVRSTechMax_nat` et al.
- §5.3 (continuous-vs-discrete distance equalities): `transInput_discreteTropVRSTechMax_eq` et al.
- §5.4 (FDH integrality & discrete equality): `discreteFDHTech`, `transInput_fdhTech_eq`,
  `transOutput_fdhTech_eq`, `transInput_fdhTech_nat`, `transOutput_fdhTech_nat`,
  `transInput_discreteFDHTech_eq`, `transOutput_discreteFDHTech_eq`.
- §5.5 (numerical example, Tables 1–2): `table1Data`, `table2_firm2_output_scores`,
  `table2_firm4_efficient`, `table2_firm7_efficient`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

section DiscreteSets

/-- Cast an $\mathbb{N}$-valued production dataset into $\mathbb{R}^m \times \mathbb{R}^n$. -/
def natDataCast {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    Fin l → (Fin m → ℝ) × (Fin n → ℝ) :=
  fun k ↦ (fun i ↦ ((A k).1 i : ℝ), fun j ↦ ((A k).2 j : ℝ))

theorem natDataCast_def {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    natDataCast A = fun k ↦ (fun i ↦ ((A k).1 i : ℝ), fun j ↦ ((A k).2 j : ℝ)) := rfl

@[simp, grind =] theorem natDataCast_apply {l m n : ℕ}
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (k : Fin l) :
    natDataCast A k = (fun i ↦ ((A k).1 i : ℝ), fun j ↦ ((A k).2 j : ℝ)) := rfl

lemma natDataCast_nonneg {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (k : Fin l) :
    (natDataCast A k).1 ∈ nonnegOrthant m ∧ (natDataCast A k).2 ∈ nonnegOrthant n :=
  ⟨fun _ ↦ Nat.cast_nonneg _, fun _ ↦ Nat.cast_nonneg _⟩

/-- The nonnegative integer lattice $\mathbb{N}^m \times \mathbb{N}^n$ embedded in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
def natLattice (m n : ℕ) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ i, ∃ a : ℕ, p.1 i = (a : ℝ)) ∧ (∀ j, ∃ b : ℕ, p.2 j = (b : ℝ))}

theorem natLattice_def (m n : ℕ) :
    natLattice m n = {p | (∀ i, ∃ a : ℕ, p.1 i = (a : ℝ)) ∧
      (∀ j, ∃ b : ℕ, p.2 j = (b : ℝ))} := rfl

@[simp, grind =] theorem mem_natLattice_iff {m n : ℕ} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ natLattice m n ↔ (∀ i, ∃ a : ℕ, p.1 i = (a : ℝ)) ∧ (∀ j, ∃ b : ℕ, p.2 j = (b : ℝ)) :=
  Iff.rfl

lemma natDataCast_mem_natLattice {l m n : ℕ}
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (k : Fin l) :
    natDataCast A k ∈ natLattice m n :=
  ⟨fun i ↦ ⟨(A k).1 i, rfl⟩, fun j ↦ ⟨(A k).2 j, rfl⟩⟩

/-- Discrete Max-Plus VRS production set $Z_{\mathbb{Q}_\infty, V}(A) =
T_{\mathbb{Q}_\infty, V}(A) \cap \mathbb{N}^d$. -/
def discreteTropVRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropVRSTechMax (natDataCast A) ∩ natLattice m n

theorem discreteTropVRSTechMax_def {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    discreteTropVRSTechMax A = tropVRSTechMax (natDataCast A) ∩ natLattice m n := rfl

@[simp, grind =] theorem mem_discreteTropVRSTechMax_iff {l m n : ℕ}
    {A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteTropVRSTechMax A ↔ p ∈ tropVRSTechMax (natDataCast A) ∧ p ∈ natLattice m n :=
  Iff.rfl

/-- Discrete Max-Plus CRS production set $Z_{\mathbb{Q}_\infty, C}(A) =
T_{\mathbb{Q}_\infty, C}(A) \cap \mathbb{N}^d$. -/
def discreteTropCRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropCRSTechMax (natDataCast A) ∩ natLattice m n

theorem discreteTropCRSTechMax_def {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    discreteTropCRSTechMax A = tropCRSTechMax (natDataCast A) ∩ natLattice m n := rfl

@[simp, grind =] theorem mem_discreteTropCRSTechMax_iff {l m n : ℕ}
    {A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteTropCRSTechMax A ↔ p ∈ tropCRSTechMax (natDataCast A) ∧ p ∈ natLattice m n :=
  Iff.rfl

/-- Discrete Min-Plus VRS production set $Z_{\mathbb{Q}_{-\infty}, V}(A) =
T_{\mathbb{Q}_{-\infty}, V}(A) \cap \mathbb{N}^d$. -/
def discreteTropVRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropVRSTechMin (natDataCast A) ∩ natLattice m n

theorem discreteTropVRSTechMin_def {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    discreteTropVRSTechMin A = tropVRSTechMin (natDataCast A) ∩ natLattice m n := rfl

@[simp, grind =] theorem mem_discreteTropVRSTechMin_iff {l m n : ℕ}
    {A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteTropVRSTechMin A ↔ p ∈ tropVRSTechMin (natDataCast A) ∧ p ∈ natLattice m n :=
  Iff.rfl

/-- Discrete Min-Plus CRS production set $Z_{\mathbb{Q}_{-\infty}, C}(A) =
T_{\mathbb{Q}_{-\infty}, C}(A) \cap \mathbb{N}^d$. -/
def discreteTropCRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropCRSTechMin (natDataCast A) ∩ natLattice m n

theorem discreteTropCRSTechMin_def {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    discreteTropCRSTechMin A = tropCRSTechMin (natDataCast A) ∩ natLattice m n := rfl

@[simp, grind =] theorem mem_discreteTropCRSTechMin_iff {l m n : ℕ}
    {A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteTropCRSTechMin A ↔ p ∈ tropCRSTechMin (natDataCast A) ∧ p ∈ natLattice m n :=
  Iff.rfl

/-- Discrete Free Disposal Hull production set $Z_F(A) = T_F(A) \cap \mathbb{N}^d$. -/
def discreteFDHTech {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := fdhTech (natDataCast A) ∩ natLattice m n

theorem discreteFDHTech_def {l m n : ℕ} (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) :
    discreteFDHTech A = fdhTech (natDataCast A) ∩ natLattice m n := rfl

@[simp, grind =] theorem mem_discreteFDHTech_iff {l m n : ℕ}
    {A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ discreteFDHTech A ↔ p ∈ fdhTech (natDataCast A) ∧ p ∈ natLattice m n := Iff.rfl

end DiscreteSets

section IntegerDistanceValues

private lemma exists_int_add {a b : ℝ} (ha : ∃ z : ℤ, a = (z : ℝ))
    (hb : ∃ z : ℤ, b = (z : ℝ)) : ∃ z : ℤ, a + b = (z : ℝ) := by
  rcases ha with ⟨z₁, rfl⟩; rcases hb with ⟨z₂, rfl⟩; exact ⟨z₁ + z₂, by push_cast; rfl⟩

private lemma exists_int_sub {a b : ℝ} (ha : ∃ z : ℤ, a = (z : ℝ))
    (hb : ∃ z : ℤ, b = (z : ℝ)) : ∃ z : ℤ, a - b = (z : ℝ) := by
  rcases ha with ⟨z₁, rfl⟩; rcases hb with ⟨z₂, rfl⟩; exact ⟨z₁ - z₂, by push_cast; rfl⟩

private lemma exists_int_neg {a : ℝ} (ha : ∃ z : ℤ, a = (z : ℝ)) :
    ∃ z : ℤ, -a = (z : ℝ) := by
  rcases ha with ⟨z, rfl⟩; exact ⟨-z, by push_cast; rfl⟩

private lemma exists_int_min {a b : ℝ} (ha : ∃ z : ℤ, a = (z : ℝ))
    (hb : ∃ z : ℤ, b = (z : ℝ)) : ∃ z : ℤ, min a b = (z : ℝ) := by
  rcases le_total a b with h | h
  · simpa [min_eq_left h] using ha
  · simpa [min_eq_right h] using hb

private lemma exists_int_ciInf {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ i, ∃ z : ℤ, f i = (z : ℝ)) : ∃ z : ℤ, (⨅ i, f i) = (z : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := f)
  simpa [hi₀] using hf i₀

private lemma exists_int_ciSup {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ i, ∃ z : ℤ, f i = (z : ℝ)) : ∃ z : ℤ, (⨆ i, f i) = (z : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := f)
  simpa [hi₀] using hf i₀

private lemma exists_int_tropBeta {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (k₁ k₂ : Fin l) :
    ∃ z : ℤ, tropBeta (natDataCast A) k₁ k₂ = (z : ℝ) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [tropBeta_def]
  exact exists_int_ciInf _ fun i ↦ exists_int_sub ⟨(A k₁).1 i, rfl⟩ ⟨(A k₂).1 i, rfl⟩

private lemma exists_int_tropBetaConj {l m n : ℕ} (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (k₁ k₂ : Fin l) :
    ∃ z : ℤ, tropBetaConj (natDataCast A) k₁ k₂ = (z : ℝ) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [tropBetaConj_def]
  exact exists_int_ciInf _ fun j ↦ exists_int_sub ⟨(A k₂).2 j, rfl⟩ ⟨(A k₁).2 j, rfl⟩

private lemma nat_of_int_cast_nonneg {v : ℝ} (hv_int : ∃ z : ℤ, v = (z : ℝ)) (hv0 : 0 ≤ v) :
    ∃ d : ℕ, v = (d : ℝ) := by
  rcases hv_int with ⟨z, rfl⟩
  have hz : 0 ≤ z := by exact_mod_cast hv0
  exact ⟨z.toNat, by exact_mod_cast (Int.toNat_of_nonneg hz).symm⟩

private lemma nat_of_ereal_int {v : ℝ} (h0 : 0 ≤ (v : EReal)) (hv_int : ∃ z : ℤ, v = (z : ℝ)) :
    ∃ d : ℕ, (v : EReal) = ((d : ℝ) : EReal) := by
  obtain ⟨d, hd⟩ := nat_of_int_cast_nonneg hv_int (EReal.coe_nonneg.mp h0)
  exact ⟨d, by rw [hd]⟩

private lemma mem_tropVRSTechMax_self_nat {l m n : ℕ}
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    natDataCast A kbar ∈ tropVRSTechMax (natDataCast A) := by
  classical
  have : Nonempty (Fin l) := ⟨kbar⟩
  refine ⟨⟨fun k ↦ if k = kbar then 0 else ⊥, ?_, fun i ↦ ciSup_le fun k ↦ ?_,
    fun j ↦ ?_⟩, natDataCast_nonneg A kbar⟩
  · refine le_antisymm (ciSup_le fun k ↦ by dsimp only; split_ifs <;> simp) ?_
    exact le_ciSup_of_le (Set.finite_range fun k : Fin l ↦
      if k = kbar then (0 : WithBot ℝ) else ⊥).bddAbove kbar (by simp)
  · dsimp only; split_ifs with h <;> simp [h]
  · exact le_ciSup_of_le (Set.finite_range fun k : Fin l ↦
      (if k = kbar then (0 : WithBot ℝ) else ⊥) + ((natDataCast A k).2 j : WithBot ℝ)).bddAbove
      kbar (by simp)

private lemma mem_tropCRSTechMax_self_nat {l m n : ℕ}
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    natDataCast A kbar ∈ tropCRSTechMax (natDataCast A) :=
  tropVRSTechMax_subset_tropCRSTechMax _ (mem_tropVRSTechMax_self_nat A kbar)

private lemma mem_tropVRSTechMin_self_nat {l m n : ℕ}
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    natDataCast A kbar ∈ tropVRSTechMin (natDataCast A) := by
  classical
  have : Nonempty (Fin l) := ⟨kbar⟩
  refine ⟨⟨fun k ↦ if k = kbar then 0 else ⊤, ?_, fun i ↦ ?_, fun j ↦ le_ciInf fun k ↦ ?_⟩,
    natDataCast_nonneg A kbar⟩
  · refine le_antisymm ?_ (le_ciInf fun k ↦ by dsimp only; split_ifs <;> simp)
    exact ciInf_le_of_le (Set.finite_range fun k : Fin l ↦
      if k = kbar then (0 : WithTop ℝ) else ⊤).bddBelow kbar (by simp)
  · exact ciInf_le_of_le (Set.finite_range fun k : Fin l ↦
      (if k = kbar then (0 : WithTop ℝ) else ⊤) + ((natDataCast A k).1 i : WithTop ℝ)).bddBelow
      kbar (by simp)
  · dsimp only; split_ifs with h <;> simp [h]

private lemma mem_tropCRSTechMin_self_nat {l m n : ℕ}
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    natDataCast A kbar ∈ tropCRSTechMin (natDataCast A) :=
  tropVRSTechMin_subset_tropCRSTechMin _ (mem_tropVRSTechMin_self_nat A kbar)

/-- $\mathbb{D}_{\mathrm{in}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_\infty, V}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transInput_tropVRSTechMax_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transInput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropVRSTechMax (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hval : ∃ z : ℤ, tropVRSMaxInputVal (natDataCast A) kbar = (z : ℝ) := by
    rw [tropVRSMaxInputVal_def]
    refine exists_int_min (exists_int_ciInf _ fun j ↦ ?_)
      (exists_int_ciSup _ fun k ↦ exists_int_tropBeta hm A kbar k)
    have : Nonempty {k : Fin l // (natDataCast A kbar).2 j ≤ (natDataCast A k).2 j} :=
      ⟨⟨kbar, le_rfl⟩⟩
    exact exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_add (exists_int_neg ⟨(A kbar).2 j, rfl⟩) ⟨(A k.1).2 j, rfl⟩)
      (exists_int_tropBeta hm A kbar k.1)
  rw [transInput_tropVRSTechMax_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (by
    rw [← transInput_tropVRSTechMax_eq hm hn (natDataCast_nonneg A) kbar]
    exact transInput_nonneg_of_mem (mem_tropVRSTechMax_self_nat A kbar)) hval

/-- $\mathbb{D}_{\mathrm{out}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_\infty, V}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transOutput_tropVRSTechMax_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropVRSTechMax (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hval : ∃ z : ℤ, tropVRSMaxOutputVal (natDataCast A) kbar = (z : ℝ) := by
    rw [tropVRSMaxOutputVal_def]
    refine exists_int_ciInf _ fun j ↦ exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_add (exists_int_neg ⟨(A kbar).2 j, rfl⟩) ⟨(A k).2 j, rfl⟩)
      (exists_int_min (exists_int_tropBeta hm A kbar k) ⟨0, by simp⟩)
  rw [transOutput_tropVRSTechMax_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (EReal.coe_nonneg.mpr
    (zero_le_tropVRSMaxOutputVal hm hn (natDataCast A) kbar)) hval

/-- $\mathbb{D}_{\mathrm{in}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_\infty, C}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transInput_tropCRSTechMax_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transInput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropCRSTechMax (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hval : ∃ z : ℤ, min (⨅ i : Fin m, (natDataCast A kbar).1 i)
      (tropCRSMaxVal (natDataCast A) kbar) = (z : ℝ) := by
    refine exists_int_min (exists_int_ciInf _ fun i ↦ ⟨(A kbar).1 i, rfl⟩) ?_
    rw [tropCRSMaxVal_def]
    exact exists_int_ciInf _ fun j ↦ exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_add (exists_int_neg ⟨(A kbar).2 j, rfl⟩) ⟨(A k).2 j, rfl⟩)
      (exists_int_tropBeta hm A kbar k)
  rw [transInput_tropCRSTechMax_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (by
    rw [← transInput_tropCRSTechMax_eq hm hn (natDataCast_nonneg A) kbar]
    exact transInput_nonneg_of_mem (mem_tropCRSTechMax_self_nat A kbar)) hval

/-- $\mathbb{D}_{\mathrm{out}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_\infty, C}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transOutput_tropCRSTechMax_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropCRSTechMax (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hval : ∃ z : ℤ, tropCRSMaxVal (natDataCast A) kbar = (z : ℝ) := by
    rw [tropCRSMaxVal_def]
    exact exists_int_ciInf _ fun j ↦ exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_add (exists_int_neg ⟨(A kbar).2 j, rfl⟩) ⟨(A k).2 j, rfl⟩)
      (exists_int_tropBeta hm A kbar k)
  rw [transOutput_tropCRSTechMax_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (EReal.coe_nonneg.mpr
    (zero_le_tropCRSMaxVal hm hn (natDataCast A) kbar)) hval

/-- $\mathbb{D}_{\mathrm{in}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_{-\infty}, V}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transInput_tropVRSTechMin_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transInput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropVRSTechMin (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hval : ∃ z : ℤ, tropVRSMinInputVal (natDataCast A) kbar = (z : ℝ) := by
    rw [tropVRSMinInputVal_def]
    exact exists_int_ciInf _ fun i ↦ exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_sub ⟨(A kbar).1 i, rfl⟩ ⟨(A k).1 i, rfl⟩)
      (exists_int_min (exists_int_tropBetaConj hn A kbar k) ⟨0, by simp⟩)
  rw [transInput_tropVRSTechMin_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (by
    rw [← transInput_tropVRSTechMin_eq hm hn (natDataCast_nonneg A) kbar]
    exact transInput_nonneg_of_mem (mem_tropVRSTechMin_self_nat A kbar)) hval

/-- $\mathbb{D}_{\mathrm{out}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_{-\infty}, V}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transOutput_tropVRSTechMin_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropVRSTechMin (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hval : ∃ z : ℤ, tropVRSMinOutputVal (natDataCast A) kbar = (z : ℝ) := by
    rw [tropVRSMinOutputVal_def]
    refine exists_int_min (exists_int_ciInf _ fun i ↦ ?_)
      (exists_int_ciSup _ fun k ↦ exists_int_tropBetaConj hn A kbar k)
    have : Nonempty {k : Fin l // (natDataCast A k).1 i ≤ (natDataCast A kbar).1 i} :=
      ⟨⟨kbar, le_rfl⟩⟩
    exact exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_sub ⟨(A kbar).1 i, rfl⟩ ⟨(A k.1).1 i, rfl⟩)
      (exists_int_tropBetaConj hn A kbar k.1)
  rw [transOutput_tropVRSTechMin_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (EReal.coe_nonneg.mpr
    (zero_le_tropVRSMinOutputVal hm hn (natDataCast A) kbar)) hval

/-- $\mathbb{D}_{\mathrm{in}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_{-\infty}, C}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transInput_tropCRSTechMin_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transInput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropCRSTechMin (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hval : ∃ z : ℤ, min (⨅ i : Fin m, (natDataCast A kbar).1 i)
      (tropCRSMinVal (natDataCast A) kbar) = (z : ℝ) := by
    refine exists_int_min (exists_int_ciInf _ fun i ↦ ⟨(A kbar).1 i, rfl⟩) ?_
    rw [tropCRSMinVal_def]
    exact exists_int_ciInf _ fun i ↦ exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_sub ⟨(A kbar).1 i, rfl⟩ ⟨(A k).1 i, rfl⟩)
      (exists_int_tropBetaConj hn A kbar k)
  rw [transInput_tropCRSTechMin_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (by
    rw [← transInput_tropCRSTechMin_eq hm hn (natDataCast_nonneg A) kbar]
    exact transInput_nonneg_of_mem (mem_tropCRSTechMin_self_nat A kbar)) hval

/-- $\mathbb{D}_{\mathrm{out}}(x_{\bar k}, y_{\bar k}, T_{\mathbb{Q}_{-\infty}, C}(A)) \in
\mathbb{N}$ for $A \subset \mathbb{N}^{m+n}$ (§5.3). -/
theorem transOutput_tropCRSTechMin_nat {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
      (tropCRSTechMin (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin l) := ⟨kbar⟩
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hval : ∃ z : ℤ, tropCRSMinVal (natDataCast A) kbar = (z : ℝ) := by
    rw [tropCRSMinVal_def]
    exact exists_int_ciInf _ fun i ↦ exists_int_ciSup _ fun k ↦ exists_int_add
      (exists_int_sub ⟨(A kbar).1 i, rfl⟩ ⟨(A k).1 i, rfl⟩)
      (exists_int_tropBetaConj hn A kbar k)
  rw [transOutput_tropCRSTechMin_eq hm hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (EReal.coe_nonneg.mpr
    (zero_le_tropCRSMinVal hm hn (natDataCast A) kbar)) hval

end IntegerDistanceValues

section DiscreteVsContinuousEquivalence

private lemma transInput_inter_natLattice_eq_of_nat {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT_nn : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hxy_lat : (x, y) ∈ natLattice m n) {d : ℕ}
    (hval : transInput x y T = ((d : ℝ) : EReal))
    (hatt : ((fun i ↦ x i - (d : ℝ)), y) ∈ T) :
    transInput x y (T ∩ natLattice m n) = transInput x y T := by
  refine le_antisymm (transInput_mono_tech x y Set.inter_subset_left) ?_
  rw [hval]
  refine le_transInput_of_mem ⟨hatt, fun i ↦ ?_, hxy_lat.2⟩
  obtain ⟨a, ha⟩ := hxy_lat.1 i
  dsimp only at ha
  have hnn : 0 ≤ x i - (d : ℝ) := (hT_nn hatt).1 i
  have hda : d ≤ a := by exact_mod_cast (by linarith : (d : ℝ) ≤ (a : ℝ))
  exact ⟨a - d, by dsimp only; rw [ha, Nat.cast_sub hda]⟩

private lemma transOutput_inter_natLattice_eq_of_nat {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hxy_lat : (x, y) ∈ natLattice m n) {d : ℕ}
    (hval : transOutput x y T = ((d : ℝ) : EReal))
    (hatt : (x, (fun j ↦ y j + (d : ℝ))) ∈ T) :
    transOutput x y (T ∩ natLattice m n) = transOutput x y T := by
  refine le_antisymm (transOutput_mono_tech x y Set.inter_subset_left) ?_
  rw [hval]
  refine le_transOutput_of_mem ⟨hatt, hxy_lat.1, fun j ↦ ?_⟩
  obtain ⟨b, hb⟩ := hxy_lat.2 j
  dsimp only at hb
  exact ⟨b + d, by dsimp only; rw [hb, Nat.cast_add]⟩

/-- Continuous vs. discrete input distance equality for $T_{\mathbb{Q}_\infty, V}(A)$ (§5.3). -/
theorem transInput_discreteTropVRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transInput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropVRSTechMax A) =
      transInput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropVRSTechMax (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transInput_tropVRSTechMax_nat hm hn A kbar
  have hT : IsProductionTech (tropVRSTechMax (natDataCast A)) :=
    isProductionTech_tropVRSTechMax (natDataCast A)
  have hatt := (transInput_attained_of_mem hm (mem_tropVRSTechMax_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transInput_inter_natLattice_eq_of_nat hT.subset_nonnegOrthant
    (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete output distance equality for $T_{\mathbb{Q}_\infty, V}(A)$ (§5.3). -/
theorem transOutput_discreteTropVRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transOutput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropVRSTechMax A) =
      transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropVRSTechMax (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transOutput_tropVRSTechMax_nat hm hn A kbar
  have : IsProductionTech (tropVRSTechMax (natDataCast A)) :=
    isProductionTech_tropVRSTechMax (natDataCast A)
  have hatt := (transOutput_attained_of_mem hn (mem_tropVRSTechMax_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transOutput_inter_natLattice_eq_of_nat (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete input distance equality for $T_{\mathbb{Q}_\infty, C}(A)$ (§5.3). -/
theorem transInput_discreteTropCRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transInput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropCRSTechMax A) =
      transInput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropCRSTechMax (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transInput_tropCRSTechMax_nat hm hn A kbar
  have hT : IsProductionTech (tropCRSTechMax (natDataCast A)) :=
    isProductionTech_tropCRSTechMax hm (natDataCast A)
  have hatt := (transInput_attained_of_mem hm (mem_tropCRSTechMax_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transInput_inter_natLattice_eq_of_nat hT.subset_nonnegOrthant
    (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete output distance equality for $T_{\mathbb{Q}_\infty, C}(A)$ (§5.3). -/
theorem transOutput_discreteTropCRSTechMax_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transOutput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropCRSTechMax A) =
      transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropCRSTechMax (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transOutput_tropCRSTechMax_nat hm hn A kbar
  have : IsProductionTech (tropCRSTechMax (natDataCast A)) :=
    isProductionTech_tropCRSTechMax hm (natDataCast A)
  have hatt := (transOutput_attained_of_mem hn (mem_tropCRSTechMax_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transOutput_inter_natLattice_eq_of_nat (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete input distance equality for $T_{\mathbb{Q}_{-\infty}, V}(A)$ (§5.3). -/
theorem transInput_discreteTropVRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transInput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropVRSTechMin A) =
      transInput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropVRSTechMin (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transInput_tropVRSTechMin_nat hm hn A kbar
  have hT : IsProductionTech (tropVRSTechMin (natDataCast A)) :=
    isProductionTech_tropVRSTechMin (natDataCast A)
  have hatt := (transInput_attained_of_mem hm (mem_tropVRSTechMin_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transInput_inter_natLattice_eq_of_nat hT.subset_nonnegOrthant
    (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete output distance equality for $T_{\mathbb{Q}_{-\infty}, V}(A)$ (§5.3). -/
theorem transOutput_discreteTropVRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transOutput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropVRSTechMin A) =
      transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropVRSTechMin (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transOutput_tropVRSTechMin_nat hm hn A kbar
  have : IsProductionTech (tropVRSTechMin (natDataCast A)) :=
    isProductionTech_tropVRSTechMin (natDataCast A)
  have hatt := (transOutput_attained_of_mem hn (mem_tropVRSTechMin_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transOutput_inter_natLattice_eq_of_nat (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete input distance equality for $T_{\mathbb{Q}_{-\infty}, C}(A)$ (§5.3). -/
theorem transInput_discreteTropCRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transInput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropCRSTechMin A) =
      transInput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropCRSTechMin (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transInput_tropCRSTechMin_nat hm hn A kbar
  have hT : IsProductionTech (tropCRSTechMin (natDataCast A)) :=
    isProductionTech_tropCRSTechMin hm (natDataCast A)
  have hatt := (transInput_attained_of_mem hm (mem_tropCRSTechMin_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transInput_inter_natLattice_eq_of_nat hT.subset_nonnegOrthant
    (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete output distance equality for $T_{\mathbb{Q}_{-\infty}, C}(A)$ (§5.3). -/
theorem transOutput_discreteTropCRSTechMin_eq {l m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transOutput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteTropCRSTechMin A) =
      transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
        (tropCRSTechMin (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transOutput_tropCRSTechMin_nat hm hn A kbar
  have : IsProductionTech (tropCRSTechMin (natDataCast A)) :=
    isProductionTech_tropCRSTechMin hm (natDataCast A)
  have hatt := (transOutput_attained_of_mem hn (mem_tropCRSTechMin_self_nat A kbar)).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transOutput_inter_natLattice_eq_of_nat (natDataCast_mem_natLattice A kbar) hd hatt

end DiscreteVsContinuousEquivalence

section FreeDisposalHullDiscrete

/-- Closed-form input translation distance value for FDH at unit $\bar k$. -/
noncomputable def fdhInputVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  ⨆ k : {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j}, ⨅ i : Fin m, (A kbar).1 i - (A k.1).1 i

/-- Closed-form output translation distance value for FDH at unit $\bar k$. -/
noncomputable def fdhOutputVal {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) : ℝ :=
  ⨆ k : {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i}, ⨅ j : Fin n, (A k.1).2 j - (A kbar).2 j

theorem fdhInputVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) :
    fdhInputVal A kbar =
      ⨆ k : {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j},
        ⨅ i : Fin m, (A kbar).1 i - (A k.1).1 i := rfl

theorem fdhOutputVal_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (kbar : Fin l) :
    fdhOutputVal A kbar =
      ⨆ k : {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i},
        ⨅ j : Fin n, (A k.1).2 j - (A kbar).2 j := rfl

private lemma zero_le_fdhInputVal {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) : 0 ≤ fdhInputVal A kbar := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j} := ⟨⟨kbar, fun _ ↦ le_rfl⟩⟩
  let k₀ : {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j} := ⟨kbar, fun _ ↦ le_rfl⟩
  have hk := le_ciSup (Set.finite_range
    fun k : {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j} ↦
      ⨅ i : Fin m, (A kbar).1 i - (A k.1).1 i).bddAbove k₀
  simpa [fdhInputVal, k₀] using hk

private lemma zero_le_fdhOutputVal {l m n : ℕ} (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (kbar : Fin l) : 0 ≤ fdhOutputVal A kbar := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i} := ⟨⟨kbar, fun _ ↦ le_rfl⟩⟩
  let k₀ : {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i} := ⟨kbar, fun _ ↦ le_rfl⟩
  have hk := le_ciSup (Set.finite_range
    fun k : {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i} ↦
      ⨅ j : Fin n, (A k.1).2 j - (A kbar).2 j).bddAbove k₀
  simpa [fdhOutputVal, k₀] using hk

/-- Closed-form input translation distance for $T_F(A)$ on nonnegative data. -/
theorem transInput_fdhTech_eq {l m n : ℕ} (hm : 1 ≤ m)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transInput (A kbar).1 (A kbar).2 (fdhTech A) = (fdhInputVal A kbar : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j} := ⟨⟨kbar, fun _ ↦ le_rfl⟩⟩
  refine le_antisymm ?_ (le_transInput_of_mem ?_)
  · refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_fdhTech_iff] at hmem
    rcases hmem with ⟨_, _, k, hle, hge⟩
    have hbd : delta ≤ ⨅ i : Fin m, (A kbar).1 i - (A k).1 i :=
      le_ciInf fun i ↦ by linarith [hle i]
    exact hbd.trans (le_ciSup (Set.finite_range
      fun k' : {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j} ↦
        ⨅ i : Fin m, (A kbar).1 i - (A k'.1).1 i).bddAbove ⟨k, hge⟩)
  · obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
      (f := fun k : {k : Fin l // ∀ j, (A kbar).2 j ≤ (A k).2 j} ↦
        ⨅ i : Fin m, (A kbar).1 i - (A k.1).1 i)
    rw [mem_fdhTech_iff]
    refine ⟨fun i ↦ ?_, (hA kbar).2, k₁.1, fun i ↦ ?_, k₁.2⟩
    · have hi : fdhInputVal A kbar ≤ (A kbar).1 i - (A k₁.1).1 i :=
        hk₁.symm.le.trans (ciInf_le (Set.finite_range
          fun i' : Fin m ↦ (A kbar).1 i' - (A k₁.1).1 i').bddBelow i)
      linarith [(hA k₁.1).1 i]
    · have hi : fdhInputVal A kbar ≤ (A kbar).1 i - (A k₁.1).1 i :=
        hk₁.symm.le.trans (ciInf_le (Set.finite_range
          fun i' : Fin m ↦ (A kbar).1 i' - (A k₁.1).1 i').bddBelow i)
      linarith

/-- Closed-form output translation distance for $T_F(A)$ on nonnegative data. -/
theorem transOutput_fdhTech_eq {l m n : ℕ} (hn : 1 ≤ n)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) (kbar : Fin l) :
    transOutput (A kbar).1 (A kbar).2 (fdhTech A) = (fdhOutputVal A kbar : EReal) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i} := ⟨⟨kbar, fun _ ↦ le_rfl⟩⟩
  refine le_antisymm ?_ (le_transOutput_of_mem ?_)
  · refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    rw [mem_fdhTech_iff] at hmem
    rcases hmem with ⟨_, _, k, hle, hge⟩
    have hbd : delta ≤ ⨅ j : Fin n, (A k).2 j - (A kbar).2 j :=
      le_ciInf fun j ↦ by linarith [hge j]
    exact hbd.trans (le_ciSup (Set.finite_range
      fun k' : {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i} ↦
        ⨅ j : Fin n, (A k'.1).2 j - (A kbar).2 j).bddAbove ⟨k, hle⟩)
  · obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite
      (f := fun k : {k : Fin l // ∀ i, (A k).1 i ≤ (A kbar).1 i} ↦
        ⨅ j : Fin n, (A k.1).2 j - (A kbar).2 j)
    rw [mem_fdhTech_iff]
    refine ⟨(hA kbar).1, fun j ↦ add_nonneg ((hA kbar).2 j) (zero_le_fdhOutputVal hn A kbar),
      k₁.1, k₁.2, fun j ↦ ?_⟩
    have hj : fdhOutputVal A kbar ≤ (A k₁.1).2 j - (A kbar).2 j :=
      hk₁.symm.le.trans (ciInf_le (Set.finite_range
        fun j' : Fin n ↦ (A k₁.1).2 j' - (A kbar).2 j').bddBelow j)
    linarith

/-- $\mathbb{D}_{\mathrm{in}}(x_{\bar k}, y_{\bar k}, T_F(A)) \in \mathbb{N}$ for
$A \subset \mathbb{N}^{m+n}$ (§5.4). -/
theorem transInput_fdhTech_nat {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transInput (natDataCast A kbar).1 (natDataCast A kbar).2
      (fdhTech (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty {k : Fin l // ∀ j, (natDataCast A kbar).2 j ≤ (natDataCast A k).2 j} :=
    ⟨⟨kbar, fun _ ↦ le_rfl⟩⟩
  have hval : ∃ z : ℤ, fdhInputVal (natDataCast A) kbar = (z : ℝ) := by
    rw [fdhInputVal]
    exact exists_int_ciSup _ fun k ↦ exists_int_ciInf _ fun i ↦
      exists_int_sub ⟨(A kbar).1 i, rfl⟩ ⟨(A k.1).1 i, rfl⟩
  rw [transInput_fdhTech_eq hm (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (EReal.coe_nonneg.mpr (zero_le_fdhInputVal hm (natDataCast A) kbar)) hval

/-- $\mathbb{D}_{\mathrm{out}}(x_{\bar k}, y_{\bar k}, T_F(A)) \in \mathbb{N}$ for
$A \subset \mathbb{N}^{m+n}$ (§5.4). -/
theorem transOutput_fdhTech_nat {l m n : ℕ} (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    ∃ d : ℕ, transOutput (natDataCast A kbar).1 (natDataCast A kbar).2
      (fdhTech (natDataCast A)) = ((d : ℝ) : EReal) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have : Nonempty {k : Fin l // ∀ i, (natDataCast A k).1 i ≤ (natDataCast A kbar).1 i} :=
    ⟨⟨kbar, fun _ ↦ le_rfl⟩⟩
  have hval : ∃ z : ℤ, fdhOutputVal (natDataCast A) kbar = (z : ℝ) := by
    rw [fdhOutputVal]
    exact exists_int_ciSup _ fun k ↦ exists_int_ciInf _ fun j ↦
      exists_int_sub ⟨(A k.1).2 j, rfl⟩ ⟨(A kbar).2 j, rfl⟩
  rw [transOutput_fdhTech_eq hn (natDataCast_nonneg A) kbar]
  exact nat_of_ereal_int (EReal.coe_nonneg.mpr (zero_le_fdhOutputVal hn (natDataCast A) kbar)) hval

/-- Continuous vs. discrete input distance equality for FDH $T_F(A)$ (§5.4). -/
theorem transInput_discreteFDHTech_eq {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transInput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteFDHTech A) =
      transInput (natDataCast A kbar).1 (natDataCast A kbar).2 (fdhTech (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transInput_fdhTech_nat hm A kbar
  have hmem : natDataCast A kbar ∈ fdhTech (natDataCast A) :=
    range_subset_fdhTech (natDataCast A) (natDataCast_nonneg A) ⟨kbar, rfl⟩
  have hatt := (transInput_attained_of_mem hm hmem).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transInput_inter_natLattice_eq_of_nat
    (instIsProductionTechFdhTech (natDataCast A)).subset_nonnegOrthant
    (natDataCast_mem_natLattice A kbar) hd hatt

/-- Continuous vs. discrete output distance equality for FDH $T_F(A)$ (§5.4). -/
theorem transOutput_discreteFDHTech_eq {l m n : ℕ} (hn : 1 ≤ n)
    (A : Fin l → (Fin m → ℕ) × (Fin n → ℕ)) (kbar : Fin l) :
    transOutput (natDataCast A kbar).1 (natDataCast A kbar).2 (discreteFDHTech A) =
      transOutput (natDataCast A kbar).1 (natDataCast A kbar).2 (fdhTech (natDataCast A)) := by
  obtain ⟨d, hd⟩ := transOutput_fdhTech_nat hn A kbar
  have hmem : natDataCast A kbar ∈ fdhTech (natDataCast A) :=
    range_subset_fdhTech (natDataCast A) (natDataCast_nonneg A) ⟨kbar, rfl⟩
  have hatt := (transOutput_attained_of_mem hn hmem).2.2
  have hd' := hd; dsimp only [natDataCast] at hd'
  rw [hd', EReal.toReal_coe] at hatt
  exact transOutput_inter_natLattice_eq_of_nat (natDataCast_mem_natLattice A kbar) hd hatt

end FreeDisposalHullDiscrete

section NumericalTableExample

/-- The 7-firm numerical dataset from Subsection 5.5 (Table 1): 2 inputs and 1 output. -/
def table1Data : Fin 7 → (Fin 2 → ℕ) × (Fin 1 → ℕ)
  | 0 => (![1, 3], ![2])
  | 1 => (![2, 2], ![2])
  | 2 => (![2, 1], ![2])
  | 3 => (![1, 3], ![3])
  | 4 => (![1, 4], ![2])
  | 5 => (![3, 2], ![3])
  | 6 => (![4, 4], ![5])

theorem table1Data_def (k : Fin 7) :
    table1Data k = match k with
      | 0 => (![1, 3], ![2])
      | 1 => (![2, 2], ![2])
      | 2 => (![2, 1], ![2])
      | 3 => (![1, 3], ![3])
      | 4 => (![1, 4], ![2])
      | 5 => (![3, 2], ![3])
      | 6 => (![4, 4], ![5]) := by
  fin_cases k <;> rfl

@[simp] lemma table1Data_zero : table1Data 0 = (![1, 3], ![2]) := rfl
@[simp] lemma table1Data_one : table1Data 1 = (![2, 2], ![2]) := rfl
@[simp] lemma table1Data_two : table1Data 2 = (![2, 1], ![2]) := rfl
@[simp] lemma table1Data_three : table1Data 3 = (![1, 3], ![3]) := rfl
@[simp] lemma table1Data_four : table1Data 4 = (![1, 4], ![2]) := rfl
@[simp] lemma table1Data_five : table1Data 5 = (![3, 2], ![3]) := rfl
@[simp] lemma table1Data_six : table1Data 6 = (![4, 4], ![5]) := rfl

private lemma tropBeta_table1 (k₁ k₂ : Fin 7) :
    tropBeta (natDataCast table1Data) k₁ k₂ =
      min (((table1Data k₁).1 0 : ℝ) - (table1Data k₂).1 0)
        (((table1Data k₁).1 1 : ℝ) - (table1Data k₂).1 1) := by
  rw [tropBeta_def]
  refine le_antisymm (le_min (ciInf_le (Set.finite_range _).bddBelow 0)
    (ciInf_le (Set.finite_range _).bddBelow 1)) (le_ciInf fun i ↦ by fin_cases i <;> simp)

private lemma tropBetaConj_table1 (k₁ k₂ : Fin 7) :
    tropBetaConj (natDataCast table1Data) k₁ k₂ =
      ((table1Data k₂).2 0 : ℝ) - (table1Data k₁).2 0 := by
  rw [tropBetaConj_def, ciInf_unique]; rfl

/-- Verification of Table 2 efficiency scores for Firm 2 (index `1`): output scores `1` under
Max-Plus VRS ($\alpha = +\infty$), `1` under Min-Plus VRS ($\alpha = -\infty$), and `0` under
FDH. -/
theorem table2_firm2_output_scores :
    transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (tropVRSTechMax (natDataCast table1Data)) = 1 ∧
    transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (tropVRSTechMin (natDataCast table1Data)) = 1 ∧
    transOutput (natDataCast table1Data 1).1 (natDataCast table1Data 1).2
      (fdhTech (natDataCast table1Data)) = 0 := by
  have hmax : tropVRSMaxOutputVal (natDataCast table1Data) 1 = 1 := by
    rw [tropVRSMaxOutputVal_def, ciInf_unique]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · rw [tropBeta_table1]; fin_cases k <;>
        simp only [natDataCast_apply, table1Data, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.default_eq_zero, Nat.cast_one, Nat.cast_ofNat] <;> norm_num
    · calc (1 : ℝ) = -(natDataCast table1Data 1).2 0 + (natDataCast table1Data 6).2 0 +
            min (tropBeta (natDataCast table1Data) 1 6) 0 := by
            rw [tropBeta_table1]; simp [table1Data]; norm_num
        _ ≤ _ := le_ciSup (Set.finite_range fun k : Fin 7 ↦
            -(natDataCast table1Data 1).2 0 + (natDataCast table1Data k).2 0 +
              min (tropBeta (natDataCast table1Data) 1 k) 0).bddAbove 6
  have hmin : tropVRSMinOutputVal (natDataCast table1Data) 1 = 1 := by
    rw [tropVRSMinOutputVal_def]; refine min_eq_left ?_ |>.trans ?_
    · refine le_trans (ciInf_le (Set.finite_range _).bddBelow 1) ?_
      have : Nonempty {k : Fin 7 //
          (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1} := ⟨⟨1, le_rfl⟩⟩
      have hsub1 : (⨆ k : {k : Fin 7 //
          (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1},
          (natDataCast table1Data 1).1 1 - (natDataCast table1Data k.1).1 1 +
            tropBetaConj (natDataCast table1Data) 1 k.1) ≤ 1 := by
        refine ciSup_le fun ⟨k, hk⟩ ↦ ?_
        have hkr : (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1 := hk
        rw [tropBetaConj_table1 1 k]
        fin_cases k <;> simp_all only [natDataCast_apply, table1Data, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat] <;> norm_num
      have hsup : 1 ≤ ⨆ k : Fin 7, tropBetaConj (natDataCast table1Data) 1 k := by
        calc (1 : ℝ) ≤ tropBetaConj (natDataCast table1Data) 1 6 := by
              rw [tropBetaConj_table1]; simp [table1Data]; norm_num
          _ ≤ _ := le_ciSup (Set.finite_range _).bddAbove 6
      exact hsub1.trans hsup
    · have : Nonempty {k : Fin 7 //
          (natDataCast table1Data k).1 0 ≤ (natDataCast table1Data 1).1 0} := ⟨⟨1, le_rfl⟩⟩
      have : Nonempty {k : Fin 7 //
          (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1} := ⟨⟨1, le_rfl⟩⟩
      have h0 : 1 ≤ (⨆ k : {k : Fin 7 //
          (natDataCast table1Data k).1 0 ≤ (natDataCast table1Data 1).1 0},
          (natDataCast table1Data 1).1 0 - (natDataCast table1Data k.1).1 0 +
            tropBetaConj (natDataCast table1Data) 1 k.1) := by
        have hk3 : (natDataCast table1Data 3).1 0 ≤ (natDataCast table1Data 1).1 0 := by
          simp [table1Data]
        calc (1 : ℝ) ≤ (natDataCast table1Data 1).1 0 - (natDataCast table1Data 3).1 0 +
              tropBetaConj (natDataCast table1Data) 1 3 := by
              rw [tropBetaConj_table1]; simp [table1Data]; norm_num
          _ ≤ _ := le_ciSup (Set.finite_range fun k' : {k : Fin 7 //
              (natDataCast table1Data k).1 0 ≤ (natDataCast table1Data 1).1 0} ↦
                (natDataCast table1Data 1).1 0 - (natDataCast table1Data k'.1).1 0 +
                  tropBetaConj (natDataCast table1Data) 1 k'.1).bddAbove ⟨3, hk3⟩
      have h1 : (⨆ k : {k : Fin 7 //
          (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1},
          (natDataCast table1Data 1).1 1 - (natDataCast table1Data k.1).1 1 +
            tropBetaConj (natDataCast table1Data) 1 k.1) = 1 := by
        refine le_antisymm (ciSup_le fun ⟨k, hk⟩ ↦ ?_) ?_
        · have hkr : (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1 := hk
          rw [tropBetaConj_table1 1 k]
          fin_cases k <;> simp_all only [natDataCast_apply, table1Data, Matrix.cons_val_zero,
            Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat] <;> norm_num
        · have hk2 : (natDataCast table1Data 2).1 1 ≤ (natDataCast table1Data 1).1 1 := by
            simp [table1Data]
          calc (1 : ℝ) = (natDataCast table1Data 1).1 1 - (natDataCast table1Data 2).1 1 +
                tropBetaConj (natDataCast table1Data) 1 2 := by
                rw [tropBetaConj_table1]; simp [table1Data]; norm_num
            _ ≤ _ := le_ciSup (Set.finite_range fun k' : {k : Fin 7 //
                (natDataCast table1Data k).1 1 ≤ (natDataCast table1Data 1).1 1} ↦
                  (natDataCast table1Data 1).1 1 - (natDataCast table1Data k'.1).1 1 +
                    tropBetaConj (natDataCast table1Data) 1 k'.1).bddAbove ⟨2, hk2⟩
      refine le_antisymm ((ciInf_le (Set.finite_range _).bddBelow 1).trans_eq h1)
        (le_ciInf fun i ↦ ?_)
      fin_cases i
      · exact h0
      · exact h1.ge
  have hfdh : fdhOutputVal (natDataCast table1Data) 1 = 0 := by
    rw [fdhOutputVal]
    have : Nonempty {k : Fin 7 // ∀ i, (natDataCast table1Data k).1 i ≤
        (natDataCast table1Data 1).1 i} := ⟨⟨1, fun _ ↦ le_rfl⟩⟩
    refine le_antisymm (ciSup_le fun ⟨k, hk⟩ ↦ ?_) ?_
    · rw [ciInf_unique]
      have hk0 := hk 0; have hk1 := hk 1
      fin_cases k <;> simp_all only [natDataCast_apply, table1Data, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.default_eq_zero, Nat.cast_one, Nat.cast_ofNat] <;> linarith
    · exact zero_le_fdhOutputVal (le_refl 1) (natDataCast table1Data) 1
  refine ⟨?_, ?_, ?_⟩
  · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 1,
      hmax]; norm_cast
  · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 1,
      hmin]; norm_cast
  · rw [transOutput_fdhTech_eq (le_refl 1) (natDataCast_nonneg table1Data) 1, hfdh]; norm_cast

/-- Verification of Table 2 efficiency scores for Firm 4 (index `3`): `0` across Max-Plus VRS,
Min-Plus VRS, and FDH. -/
theorem table2_firm4_efficient :
    transOutput (natDataCast table1Data 3).1 (natDataCast table1Data 3).2
      (tropVRSTechMax (natDataCast table1Data)) = 0 ∧
    transOutput (natDataCast table1Data 3).1 (natDataCast table1Data 3).2
      (tropVRSTechMin (natDataCast table1Data)) = 0 ∧
    transOutput (natDataCast table1Data 3).1 (natDataCast table1Data 3).2
      (fdhTech (natDataCast table1Data)) = 0 := by
  have hmax : tropVRSMaxOutputVal (natDataCast table1Data) 3 = 0 := by
    rw [tropVRSMaxOutputVal_def, ciInf_unique]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · rw [tropBeta_table1]; fin_cases k <;>
        simp only [natDataCast_apply, table1Data, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.default_eq_zero, Nat.cast_one, Nat.cast_ofNat] <;> norm_num
    · have hk3 := le_ciSup (Set.finite_range fun k : Fin 7 ↦
        -(natDataCast table1Data 3).2 0 + (natDataCast table1Data k).2 0 +
          min (tropBeta (natDataCast table1Data) 3 k) 0).bddAbove 3
      rw [tropBeta_table1] at hk3; simpa [table1Data] using hk3
  have hmin : tropVRSMinOutputVal (natDataCast table1Data) 3 = 0 := by
    rw [tropVRSMinOutputVal_def]
    have : Nonempty {k : Fin 7 //
        (natDataCast table1Data k).1 0 ≤ (natDataCast table1Data 3).1 0} := ⟨⟨3, le_rfl⟩⟩
    refine le_antisymm ((min_le_left _ _).trans
      ((ciInf_le (Set.finite_range _).bddBelow 0).trans (ciSup_le fun ⟨k, hk⟩ ↦ ?_)))
      (zero_le_tropVRSMinOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 3)
    have hkr : (natDataCast table1Data k).1 0 ≤ (natDataCast table1Data 3).1 0 := hk
    rw [tropBetaConj_table1 3 k]
    fin_cases k <;> simp_all only [natDataCast_apply, table1Data, Matrix.cons_val_zero,
      Nat.cast_one, Nat.cast_ofNat] <;> norm_num
  have hfdh : fdhOutputVal (natDataCast table1Data) 3 = 0 := by
    rw [fdhOutputVal]
    have : Nonempty {k : Fin 7 // ∀ i, (natDataCast table1Data k).1 i ≤
        (natDataCast table1Data 3).1 i} := ⟨⟨3, fun _ ↦ le_rfl⟩⟩
    refine le_antisymm (ciSup_le fun ⟨k, hk⟩ ↦ ?_)
      (zero_le_fdhOutputVal (le_refl 1) (natDataCast table1Data) 3)
    rw [ciInf_unique]; have hk0 := hk 0; have hk1 := hk 1
    fin_cases k <;> simp_all only [natDataCast_apply, table1Data, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.default_eq_zero, Nat.cast_one, Nat.cast_ofNat] <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 3,
      hmax]; norm_cast
  · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 3,
      hmin]; norm_cast
  · rw [transOutput_fdhTech_eq (le_refl 1) (natDataCast_nonneg table1Data) 3, hfdh]; norm_cast

/-- Verification of Table 2 efficiency scores for Firm 7 (index `6`): `0` across Max-Plus VRS,
Min-Plus VRS, and FDH. -/
theorem table2_firm7_efficient :
    transOutput (natDataCast table1Data 6).1 (natDataCast table1Data 6).2
      (tropVRSTechMax (natDataCast table1Data)) = 0 ∧
    transOutput (natDataCast table1Data 6).1 (natDataCast table1Data 6).2
      (tropVRSTechMin (natDataCast table1Data)) = 0 ∧
    transOutput (natDataCast table1Data 6).1 (natDataCast table1Data 6).2
      (fdhTech (natDataCast table1Data)) = 0 := by
  have hmax : tropVRSMaxOutputVal (natDataCast table1Data) 6 = 0 := by
    rw [tropVRSMaxOutputVal_def, ciInf_unique]
    refine le_antisymm (ciSup_le fun k ↦ ?_) ?_
    · rw [tropBeta_table1]; fin_cases k <;>
        simp only [natDataCast_apply, table1Data, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.default_eq_zero, Nat.cast_one, Nat.cast_ofNat] <;> norm_num
    · have hk6 := le_ciSup (Set.finite_range fun k : Fin 7 ↦
        -(natDataCast table1Data 6).2 0 + (natDataCast table1Data k).2 0 +
          min (tropBeta (natDataCast table1Data) 6 k) 0).bddAbove 6
      rw [tropBeta_table1] at hk6; simpa [table1Data] using hk6
  have hmin : tropVRSMinOutputVal (natDataCast table1Data) 6 = 0 := by
    rw [tropVRSMinOutputVal_def]
    refine le_antisymm ((min_le_right _ _).trans (ciSup_le fun k ↦ ?_))
      (zero_le_tropVRSMinOutputVal (by decide) (le_refl 1) (natDataCast table1Data) 6)
    rw [tropBetaConj_table1]; fin_cases k <;>
      simp only [table1Data, Matrix.cons_val_zero, Nat.cast_ofNat] <;> norm_num
  have hfdh : fdhOutputVal (natDataCast table1Data) 6 = 0 := by
    rw [fdhOutputVal]
    have : Nonempty {k : Fin 7 // ∀ i, (natDataCast table1Data k).1 i ≤
        (natDataCast table1Data 6).1 i} := ⟨⟨6, fun _ ↦ le_rfl⟩⟩
    refine le_antisymm (ciSup_le fun ⟨k, hk⟩ ↦ ?_)
      (zero_le_fdhOutputVal (le_refl 1) (natDataCast table1Data) 6)
    rw [ciInf_unique]; have hk0 := hk 0; have hk1 := hk 1
    fin_cases k <;>
      simp only [natDataCast_apply, table1Data, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.default_eq_zero, Nat.cast_one, Nat.cast_ofNat] at hk0 hk1 ⊢ <;> norm_num at hk0 hk1 ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [transOutput_tropVRSTechMax_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 6,
      hmax]; norm_cast
  · rw [transOutput_tropVRSTechMin_eq (by decide) (le_refl 1) (natDataCast_nonneg table1Data) 6,
      hmin]; norm_cast
  · rw [transOutput_fdhTech_eq (le_refl 1) (natDataCast_nonneg table1Data) 6, hfdh]; norm_cast

end NumericalTableExample

section ErrataCounterexamples

/-- Two-unit dataset verifying the output DEA reduction sign $+1/\alpha$ in §4.2. -/
def outSignData : Fin 2 → (Fin 1 → ℝ) × (Fin 1 → ℝ)
  | 0 => (![1], ![1])
  | 1 => (![1], ![2])

theorem outSignData_def (k : Fin 2) :
    outSignData k = match k with
      | 0 => (![1], ![1])
      | 1 => (![1], ![2]) := by
  fin_cases k <;> rfl

@[simp] lemma outSignData_zero : outSignData 0 = (![1], ![1]) := rfl
@[simp] lemma outSignData_one : outSignData 1 = (![1], ![2]) := rfl

private lemma outSignData_nonneg (k : Fin 2) :
    (outSignData k).1 ∈ nonnegOrthant 1 ∧ (outSignData k).2 ∈ nonnegOrthant 1 := by
  fin_cases k <;> simp [outSignData, mem_nonnegOrthant_iff]

/-- Counterexample confirming the output sign $+1/\alpha$ (not $-1/\alpha$) in §4.2: on
`outSignData` at $\alpha = 1$, `transOutput = 1 ≠ -1 = -(1/1) * Real.log (farrellOutput ...)`. -/
theorem counterexample_quantized_output_sign :
    transOutput (outSignData 0).1 (outSignData 0).2 (quantizedVRSTech 1 outSignData) = 1 ∧
    -(1 / (1 : ℝ)) * Real.log (farrellOutput (sigmaMap 1 (outSignData 0).1)
      (sigmaMap 1 (outSignData 0).2) (deaVRSTech (sigmaProdMap 1 ∘ outSignData))).toReal = -1 := by
  have hmem0 : outSignData 0 ∈ quantizedVRSTech 1 outSignData :=
    mem_quantizedVRSTech_iff.mpr ⟨(outSignData_nonneg 0).1, (outSignData_nonneg 0).2,
      fun k ↦ if k = 0 then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
      by simp, fun i ↦ by fin_cases i; simp [outSignData],
      fun j ↦ by fin_cases j; simp [outSignData]⟩
  have h1 := transOutput_quantizedVRSTech_eq_farrellOutput one_pos (le_refl 1) hmem0
  have hd_le : transOutput (outSignData 0).1 (outSignData 0).2
      (quantizedVRSTech 1 outSignData) ≤ 1 := by
    rw [transOutput_def]
    refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨_, _, s, hs0, hs1, _, hge⟩ := mem_quantizedVRSTech_iff.mp hmem
    have hj := hge 0
    have hsum_pos : 0 < ∑ k, s k * Real.exp (1 * (outSignData k).2 0) := by
      rcases lt_or_eq_of_le (hs0 0) with hs0p | hs0z
      · exact (mul_pos hs0p (Real.exp_pos _)).trans_le (Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (hs0 k) (Real.exp_pos _).le) (Finset.mem_univ 0))
      · have hs1p : 0 < s 1 := by linarith [Fin.sum_univ_two s]
        exact (mul_pos hs1p (Real.exp_pos _)).trans_le (Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (hs0 k) (Real.exp_pos _).le) (Finset.mem_univ 1))
    simp only [one_div_one, one_mul] at hsum_pos hj
    have hsum_le : ∑ k : Fin 2, s k * Real.exp ((outSignData k).2 0) ≤ Real.exp 2 := by
      calc ∑ k : Fin 2, s k * Real.exp ((outSignData k).2 0) ≤
            ∑ k : Fin 2, s k * Real.exp 2 := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                fin_cases k <;> simp [outSignData])) (hs0 k)
        _ = (∑ k : Fin 2, s k) * Real.exp 2 := by rw [Finset.sum_mul]
        _ = Real.exp 2 := by rw [hs1, one_mul]
    have hlog := Real.log_le_log hsum_pos hsum_le
    rw [Real.log_exp] at hlog
    have hdj : (outSignData 0).2 0 + delta ≤ 2 := by linarith [hj.trans hlog]
    simp only [outSignData, Matrix.cons_val_zero] at hdj
    linarith
  have h1_le : (1 : EReal) ≤ transOutput (outSignData 0).1 (outSignData 0).2
      (quantizedVRSTech 1 outSignData) := le_transOutput_of_mem (by
    refine mem_quantizedVRSTech_iff.mpr ⟨fun _ ↦ by simp [outSignData],
      fun _ ↦ by simp [outSignData], fun k ↦ if k = 1 then 1 else 0,
      fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp,
      fun i ↦ by fin_cases i; simp [outSignData],
      fun j ↦ by fin_cases j; simp [outSignData]; norm_num⟩)
  have hout1 : transOutput (outSignData 0).1 (outSignData 0).2
      (quantizedVRSTech 1 outSignData) = 1 := le_antisymm (by simpa using hd_le) h1_le
  refine ⟨hout1, ?_⟩
  have hout1' := hout1; dsimp only [outSignData] at hout1'
  rw [hout1'] at h1
  have hlog1 : Real.log (farrellOutput (sigmaMap 1 (outSignData 0).1)
      (sigmaMap 1 (outSignData 0).2) (deaVRSTech (sigmaProdMap 1 ∘ outSignData))).toReal = 1 := by
    dsimp only [outSignData]; simpa using h1.symm
  rw [hlog1]; norm_num

private lemma crsCounterData_zero : crsCounterData 0 = (![1], ![1]) := rfl
private lemma crsCounterData_one : crsCounterData 1 = (![2], ![10]) := rfl

/-- Counterexample showing that on the $\mathbb{R}_+^d$-truncated quantized CRS technology at
$\alpha = 1$, $\mathbb{D}_{\mathrm{in}}$ is strictly smaller than $\mathbb{D}_{\mathrm{out}}$
(`1 < 8`) due to the nonnegativity cap $\min_i x_i = 1$. -/
theorem counterexample_quantized_crs_input_cap :
    transInput (crsCounterData 0).1 (crsCounterData 0).2 (quantizedCRSTech 1 crsCounterData) = 1 ∧
    8 ≤ transOutput (crsCounterData 0).1 (crsCounterData 0).2
      (quantizedCRSTech 1 crsCounterData) := by
  refine ⟨le_antisymm ?_ (le_transInput_of_mem ?_), le_transOutput_of_mem ?_⟩
  · rw [transInput_def]
    refine sSup_le fun _ ⟨delta, hx, hmem⟩ ↦ hx ▸ EReal.coe_le_coe_iff.mpr ?_
    have hnn := (mem_quantizedCRSTech_iff.mp hmem).1 0
    simp only [crsCounterData_zero, Matrix.cons_val_zero] at hnn
    linarith
  · refine mem_quantizedCRSTech_iff.mpr ⟨fun _ ↦ by simp [crsCounterData_zero],
      fun _ ↦ by simp [crsCounterData_zero], fun k ↦ if k = 1 then Real.exp (-2) else 0,
      fun k ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
      ⟨1, by simp [Real.exp_pos]⟩, fun i ↦ by
        fin_cases i
        simp only [crsCounterData_zero, crsCounterData_one, ne_eq, one_ne_zero, not_false_eq_true,
          div_self, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Real.exp_add, Real.log_exp]; norm_num,
      fun j ↦ by
        fin_cases j
        simp only [crsCounterData_zero, crsCounterData_one, ne_eq, one_ne_zero, not_false_eq_true,
          div_self, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Real.exp_add, Real.log_exp]; norm_num⟩
  · refine mem_quantizedCRSTech_iff.mpr ⟨fun _ ↦ by simp [crsCounterData_zero],
      fun _ ↦ by simp [crsCounterData_zero]; norm_num, fun k ↦ if k = 1 then Real.exp (-1) else 0,
      fun k ↦ by dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl],
      ⟨1, by simp [Real.exp_pos]⟩, fun i ↦ by
        fin_cases i
        simp only [crsCounterData_zero, crsCounterData_one, ne_eq, one_ne_zero, not_false_eq_true,
          div_self, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← Real.exp_add, Real.log_exp]; norm_num,
      fun j ↦ by
        fin_cases j
        simp only [crsCounterData_zero, crsCounterData_one, Nat.cast_ofNat, ne_eq, one_ne_zero,
          not_false_eq_true, div_self, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        rw [← Real.exp_add, Real.log_exp]; norm_num⟩

/-- One-vector dataset distinguishing `transHomogHull` from `posHomogHull` in §5.1. -/
def homogVsTransVec : Fin 1 → Fin 2 → ℝ
  | 0 => ![1, 0]

/-- Counterexample showing that $Hh(A) \neq Th(A)$ in §5.1: `![2, 1]` lies in the
additive translation-homothetic span `transHomogHull` but not in `posHomogHull` (since the
second coordinate stays `0`). -/
theorem counterexample_crs_homog_vs_trans :
    (![2, 1] : Fin 2 → ℝ) ∈ transHomogHull (Set.range homogVsTransVec) ∧
    (![2, 1] : Fin 2 → ℝ) ∉ posHomogHull (Set.range homogVsTransVec) := by
  constructor
  · rw [transHomogHull_def]; refine ⟨homogVsTransVec 0, ⟨0, rfl⟩, 1, ?_⟩
    ext i; fin_cases i <;> simp only [homogVsTransVec] <;> norm_num
  · rw [posHomogHull_def]; rintro ⟨p, ⟨k, rfl⟩, t, _, hpeq⟩
    have hy := congrFun hpeq 1
    fin_cases k; simp [homogVsTransVec] at hy

/-- Counterexample showing `IsKuratowskiLimit` of `nonnegHomogHull (C_n)` fails without `0 ∉ C`
(§5.1 `conlim`): $C_n = \{1/(n+1)\} \to \{0\}$, while `![1] ∈ nonnegHomogHull (C_n)` for all $n$
yet `![1] ∉ nonnegHomogHull {![0]}`. -/
theorem counterexample_conlim_origin :
    let C : ℕ → Set (Fin 1 → ℝ) := fun n ↦ {![1 / ((n : ℝ) + 1)]}
    IsKuratowskiLimit C {![0]} ∧
    (∀ n, (![1] : Fin 1 → ℝ) ∈ nonnegHomogHull (C n)) ∧
    (![1] : Fin 1 → ℝ) ∉ nonnegHomogHull {![0]} := by
  intro C
  refine ⟨?_, fun n ↦ ?_, ?_⟩
  · rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]
    refine ⟨?_, ?_⟩
    · rintro x rfl
      refine ⟨fun n ↦ ![1 / ((n : ℝ) + 1)], ?_, Eventually.of_forall fun _ ↦ rfl⟩
      exact tendsto_pi_nhds.mpr fun i ↦ by
        fin_cases i
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    · intro x φ u hφ hu hu_mem
      have hu_eq : ∀ k, u k 0 = 1 / ((φ k : ℝ) + 1) := fun k ↦ by
        have hk : u k = ![1 / ((φ k : ℝ) + 1)] := hu_mem k
        simp [hk]
      have hx0 : Tendsto (fun k ↦ u k 0) atTop (𝓝 (x 0)) :=
        (continuous_apply 0).continuousAt.tendsto.comp hu
      have hlim0 : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
      have hx_val : x 0 = 0 := tendsto_nhds_unique (by simpa [hu_eq] using hx0) hlim0
      ext i; fin_cases i; exact hx_val
  · rw [nonnegHomogHull_def]
    refine ⟨![1 / ((n : ℝ) + 1)], rfl, (n : ℝ) + 1, by positivity, ?_⟩
    ext i; fin_cases i; simp; field_simp
  · rw [nonnegHomogHull_def]; rintro ⟨p, hp, t, _, hpeq⟩
    rw [Set.mem_singleton_iff] at hp; subst hp
    have h0 := congrFun hpeq 0
    simp at h0

/-- Counterexample showing `IsKuratowskiLimit` of `(C_n + K) ∩ ℝ_+^{1+1}` fails without uniform
boundedness (§5.1 `interlim`): $C_n = \{(0, n)\} \to \emptyset$, while `(![0], ![0]) ∈
(C_n + K) ∩ ℝ_+^{1+1}` for all $n$. -/
theorem counterexample_interlim_unbounded :
    let C : ℕ → Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := fun n ↦ {(![0], ![(n : ℝ)])}
    IsKuratowskiLimit C ∅ ∧
    (∀ n, ((![0], ![0]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈
      (C n + freeDisposalCone 1 1) ∩ (nonnegOrthant 1 ×ˢ nonnegOrthant 1)) ∧
    ((![0], ![0]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∉
      ((∅ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) + freeDisposalCone 1 1) ∩
        (nonnegOrthant 1 ×ˢ nonnegOrthant 1) := by
  intro C
  refine ⟨?_, fun n ↦ ⟨?_, fun _ ↦ by simp, fun _ ↦ by simp⟩, fun h ↦ ?_⟩
  · rw [isKuratowskiLimit_iff_exists_tendsto_and_subseq]
    refine ⟨fun _ h ↦ False.elim h, ?_⟩
    intro x φ u hφ hu hu_mem
    have hsnd : Tendsto (fun k ↦ (u k).2 0) atTop (𝓝 (x.2 0)) :=
      ((continuous_apply 0).comp continuous_snd).continuousAt.tendsto.comp hu
    have hu_eq : ∀ k, (u k).2 0 = (φ k : ℝ) := fun k ↦ by
      have hk := hu_mem k; rw [Set.mem_singleton_iff] at hk; rw [hk]; rfl
    have hnot : ¬Tendsto (fun k : ℕ ↦ (φ k : ℝ)) atTop (𝓝 (x.2 0)) :=
      fun ht ↦ not_tendsto_nhds_of_tendsto_atTop
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop) (x.2 0) ht
    exact absurd (by simpa [hu_eq] using hsnd) hnot
  · refine ⟨(![0], ![(n : ℝ)]), rfl, (![0], ![-(n : ℝ)]),
      ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_⟩
    ext i <;> simp
  · simp at h

/-- Two-unit dataset with negative outputs witnessing failure of quantized VRS convergence in
§5.1. -/
def negOutData : Fin 2 → (Fin 1 → ℝ) × (Fin 2 → ℝ)
  | 0 => (![0], ![0, -1])
  | 1 => (![0], ![-1, 0])

/-- Counterexample showing VRS convergence $T_{\mathbb{Q}_{\alpha_r}, V}(A) \to
T_{\mathbb{Q}_\infty, V}(A)$ (§5.1) requires $A \subset \mathbb{R}_+^d$: on `negOutData`,
`quantizedVRSTech α negOutData = ∅` for every $\alpha > 0$, while `(![0], ![0, 0]) ∈
tropVRSTechMax negOutData`. -/
theorem counterexample_vrs_convergence_neg_output :
    (∀ α : ℝ, 0 < α → quantizedVRSTech α negOutData = ∅) ∧
    ((![0], ![0, 0]) : (Fin 1 → ℝ) × (Fin 2 → ℝ)) ∈ tropVRSTechMax negOutData := by
  constructor
  · intro α hα
    ext ⟨x, y⟩; simp only [mem_quantizedVRSTech_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hy, s, hs0, hs1, _, hge⟩
    have h0 := hge 0; have h1 := hge 1
    have hs_sum : s 0 + s 1 = 1 := by simpa [Fin.sum_univ_two] using hs1
    have hlt_exp : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rcases eq_or_lt_of_le (hs0 1) with hs1z | hs1p
    · have hs0e : s 0 = 1 := by linarith
      have hsum1 : ∑ k : Fin 2, s k * Real.exp (α * (negOutData k).2 1) = Real.exp (-α) := by
        simp [Fin.sum_univ_two, negOutData, ← hs1z, hs0e]
      rw [hsum1, Real.log_exp, one_div_mul_eq_div, le_div_iff₀ hα] at h1
      linarith [mul_nonneg (hy 1) hα.le]
    · have hsum0_lt : ∑ k : Fin 2, s k * Real.exp (α * (negOutData k).2 0) < 1 := by
        calc ∑ k : Fin 2, s k * Real.exp (α * (negOutData k).2 0)
              = s 0 + s 1 * Real.exp (-α) := by simp [Fin.sum_univ_two, negOutData]
          _ < s 0 + s 1 * 1 := by gcongr
          _ = 1 := by linarith
      have hsum0_pos : 0 < ∑ k : Fin 2, s k * Real.exp (α * (negOutData k).2 0) := by
        rw [Fin.sum_univ_two]; simp only [negOutData, Matrix.cons_val_zero, mul_zero,
          Real.exp_zero, mul_one, mul_neg]
        linarith [hs0 0, mul_pos hs1p (Real.exp_pos (-α))]
      have hlog0 : Real.log (∑ k : Fin 2, s k * Real.exp (α * (negOutData k).2 0)) < 0 :=
        Real.log_neg hsum0_pos hsum0_lt
      rw [one_div_mul_eq_div, le_div_iff₀ hα] at h0
      linarith [mul_nonneg (hy 0) hα.le]
  · refine mem_tropVRSTechMax_iff.mpr ⟨fun _ ↦ by simp, fun j ↦ by fin_cases j <;> simp,
      fun _ ↦ (0 : WithBot ℝ), ?_, fun _ ↦ ciSup_le fun k ↦ by fin_cases k <;> simp [negOutData],
      fun j ↦ ?_⟩
    · refine le_antisymm (ciSup_le fun _ ↦ le_rfl) (le_ciSup_of_le (Set.finite_range _).bddAbove
        0 le_rfl)
    · fin_cases j
      · exact le_ciSup_of_le (Set.finite_range _).bddAbove 0 (by simp [negOutData])
      · exact le_ciSup_of_le (Set.finite_range _).bddAbove 1 (by simp [negOutData])

/-- Counterexample showing Max-Plus convexity (§3.3) requires the normalization $\max\{s, t\} = 0$:
the singleton $\{0\} \subset \mathbb{R}^1$ satisfies `IsMaxPlusConvex`, whereas $(s + 0) \vee
(t + 0) = -1 \notin \{0\}$ when $s = t = -1 \le 0$. -/
theorem counterexample_maxPlusConvex_needs_norm :
    IsMaxPlusConvex ({![0]} : Set (Fin 1 → ℝ)) ∧
    (fun i : Fin 1 ↦ max (-1 + (![0] : Fin 1 → ℝ) i) (-1 + ![0] i)) ∉
      ({![0]} : Set (Fin 1 → ℝ)) := by
  refine ⟨fun x hx y hy s t _ _ hst ↦ ?_, fun hmem ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    rw [Set.mem_singleton_iff]; ext i; fin_cases i; simpa using hst
  · rw [Set.mem_singleton_iff] at hmem
    have h0 := congrFun hmem 0
    simp at h0

end ErrataCounterexamples

end Papers.arxiv_2408_08130
