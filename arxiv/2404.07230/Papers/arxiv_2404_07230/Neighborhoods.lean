module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shizhan Lu, "Interval-valued fuzzy soft
   $\beta$-covering approximation spaces", arXiv:2404.07230 (v1),
   https://arxiv.org/abs/2404.07230v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07230.Basic

/-!
# Neighborhoods in Interval-Valued Fuzzy Soft $\beta$-Covering Approximation Spaces

This module formalizes Section 3 (*Neighborhoods in IFS$\beta$CASs*) of Shizhan Lu,
*"Interval-valued fuzzy soft $\beta$-covering approximation spaces"* (`arXiv:2404.07230v1`):

1. **Interval-valued fuzzy soft $\beta$-neighborhoods (Section 3.1)**: Definition 3.3
   (`\label{def5}`, $\widetilde{SN}_x^{\beta}$), Lemma 3.4 (`\label{lem1}`, infimum and supremum
   laws on families of interval-valued numbers), Theorem 3.5 (`\label{pro7}`, reflexivity
   $\beta \le \widetilde{SN}_x^{\beta}(x)$), Theorem 3.6 (`\label{prop1}`, transitivity),
   Theorem 3.7 (`\label{prop2}`, monotonicity in $\beta$), and Theorem 3.8 (`\label{pro8}`,
   pointwise-threshold vs inclusion characterization).
2. **Soft $\beta$-neighborhoods (Section 3.2)**: Definition 3.9 (`\label{def6}`,
   $\overline{SN}_x^{\beta} = \{y \in U \mid \beta \le \widetilde{SN}_x^{\beta}(y)\}$),
   Theorem 3.10 (`\label{pro320}`, reflexivity $x \in \overline{SN}_x^{\beta}$), Theorem 3.11
   (`\label{pro321}`, membership vs subset), Theorem 3.12 (`\label{pro322}`, transitivity),
   Theorem 3.13 (`\label{pro322n1}`, order isomorphism between $\widetilde{SN}_x^{\beta}$ and
   $\overline{SN}_x^{\beta}$), Theorem 3.14 (`\label{pro322n}`, binary and indexed union/
   intersection weak-cut laws), and Example 3.15 demonstrating strict inclusion for binary and
   indexed unions on a concrete IFS$\beta$CAS.

## Main declarations

- `Papers.arxiv_2404_07230.fuzzySoftBetaNbhd`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyNbhd`.
- `Papers.arxiv_2404_07230.intervalValue_sInf_sSup_properties`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_self`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_trans`,
  `Papers.arxiv_2404_07230.fuzzySoftBetaNbhd_mono_beta`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_iff_le`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_symm_iff_eq`.
- `Papers.arxiv_2404_07230.softBetaNbhd`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.softNbhd`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.self_mem_softNbhd`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.mem_softNbhd_iff_subset`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.mem_softNbhd_trans`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.fuzzyNbhd_le_iff_softNbhd_subset`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.softNbhd_eq_iff_fuzzyNbhd_eq`,
  `Papers.arxiv_2404_07230.IVFuzzySoftBetaCoveringSpace.softNbhd_union_inter_laws`.
- `Papers.arxiv_2404_07230.example315Space`,
  `Papers.arxiv_2404_07230.example315_strict_union_inclusion`.

## Source correspondence

All anchors refer to `IntervalValuedSbetaCov.tex`
(`arXiv:2404.07230v1`):

- Definition 3.3 (`\label{def5}`, `IntervalValuedSbetaCov.tex:242-245`): `fuzzySoftBetaNbhd`,
  `IVFuzzySoftBetaCoveringSpace.fuzzyNbhd`.
- Lemma 3.4 (`\label{lem1}`, `IntervalValuedSbetaCov.tex:255-264`):
  `intervalValue_forall_le_iff_le_sInf`, `intervalValue_le_sSup_of_mem`,
  `intervalValue_sInf_anti`, `intervalValue_sInf_sSup_properties`.
- Theorem 3.5 (`\label{pro7}`, `IntervalValuedSbetaCov.tex:276-279`):
  `IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_self`.
- Theorem 3.6 (`\label{prop1}`, `IntervalValuedSbetaCov.tex:286-290`):
  `IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_trans`.
- Theorem 3.7 (`\label{prop2}`, `IntervalValuedSbetaCov.tex:305-308`):
  `fuzzySoftBetaNbhd_mono_beta`, `IVFuzzySoftBetaCoveringSpace.ofBetaLE_fuzzyNbhd_le`.
- Theorem 3.8 (`\label{pro8}`, `IntervalValuedSbetaCov.tex:317-323`):
  `IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_iff_le`,
  `IVFuzzySoftBetaCoveringSpace.beta_le_fuzzyNbhd_symm_iff_eq`.
- Definition 3.9 (`\label{def6}`, `IntervalValuedSbetaCov.tex:337-339`): `softBetaNbhd`,
  `IVFuzzySoftBetaCoveringSpace.softNbhd`.
- Theorem 3.10 (`\label{pro320}`, `IntervalValuedSbetaCov.tex:344-352`):
  `IVFuzzySoftBetaCoveringSpace.self_mem_softNbhd`.
- Theorem 3.11 (`\label{pro321}`, `IntervalValuedSbetaCov.tex:355-370`):
  `IVFuzzySoftBetaCoveringSpace.mem_softNbhd_iff_subset`.
- Theorem 3.12 (`\label{pro322}`, `IntervalValuedSbetaCov.tex:374-382`):
  `IVFuzzySoftBetaCoveringSpace.mem_softNbhd_trans`.
- Theorem 3.13 (`\label{pro322n1}`, `IntervalValuedSbetaCov.tex:385-399`):
  `IVFuzzySoftBetaCoveringSpace.fuzzyNbhd_le_iff_softNbhd_subset`,
  `IVFuzzySoftBetaCoveringSpace.softNbhd_eq_iff_fuzzyNbhd_eq`.
- Theorem 3.14 (`\label{pro322n}`, `IntervalValuedSbetaCov.tex:402-424`):
  `IVFuzzySoftBetaCoveringSpace.softNbhd_union_subset_weakCut`,
  `IVFuzzySoftBetaCoveringSpace.softNbhd_inter_eq_weakCut`,
  `IVFuzzySoftBetaCoveringSpace.iUnion_softNbhd_subset_weakCut`,
  `IVFuzzySoftBetaCoveringSpace.iInter_softNbhd_eq_weakCut`,
  `IVFuzzySoftBetaCoveringSpace.softNbhd_union_inter_laws`.
- Example 3.15 (`IntervalValuedSbetaCov.tex:428-430`): `example315Space`,
  `example315_strict_union_inclusion`.

## Formalization Notes

None in this module (in Theorem 3.14 (3)–(4) at `IntervalValuedSbetaCov.tex:408-410`, the
printed superscript `a\beta` is a typographical variant of `\beta`, as confirmed by the author's
proof at lines 417–422).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07230

open Set unitInterval FuzzySet

/-! ### Section 3.1: Interval-valued fuzzy soft $\beta$-neighborhoods -/

/-- **Definition 3.3**: The **interval-valued fuzzy soft $\beta$-neighborhood**
$\widetilde{SN}_x^{\beta} = \bigcap \{F(e) \in F(A) : \beta \le F(e)(x)\}$ of $x \in U$. -/
noncomputable def fuzzySoftBetaNbhd {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    (β : IntervalValue) (x : U) : IVFuzzySet U :=
  sInf (F '' {e ∈ A | β ≤ F e x})

lemma fuzzySoftBetaNbhd_def {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    (β : IntervalValue) (x : U) :
    fuzzySoftBetaNbhd F A β x = sInf (F '' {e ∈ A | β ≤ F e x}) := by rfl

/-- Indexed-infimum characterization of `fuzzySoftBetaNbhd`. -/
theorem fuzzySoftBetaNbhd_eq_biInf {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    (β : IntervalValue) (x : U) :
    fuzzySoftBetaNbhd F A β x = ⨅ (e ∈ A) (_ : β ≤ F e x), F e := by
  rw [fuzzySoftBetaNbhd_def, sInf_image]
  simp only [mem_ofPred_eq, iInf_and]

/-- Pointwise evaluation of `fuzzySoftBetaNbhd` at $y \in U$. -/
@[simp, grind =]
theorem fuzzySoftBetaNbhd_apply {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    (β : IntervalValue) (x y : U) :
    fuzzySoftBetaNbhd F A β x y =
      sInf ((fun G : IVFuzzySet U ↦ G y) '' (F '' {e ∈ A | β ≤ F e x})) := by rfl

/-- **Lemma 3.4 (1)**: For an interval-valued number $I_*$ and a family
$\mathcal{I}$ of interval-valued numbers, $(\forall I \in \mathcal{I},\ I_* \le I) \iff
I_* \le \bigwedge \mathcal{I}$. -/
theorem intervalValue_forall_le_iff_le_sInf (I_star : IntervalValue) (ℐ : Set IntervalValue) :
    (∀ J ∈ ℐ, I_star ≤ J) ↔ I_star ≤ sInf ℐ :=
  le_sInf_iff.symm

/-- **Lemma 3.4 (2)**: If $I_* \le I_\alpha$ for some $I_\alpha \in \mathcal{I}$,
then $I_* \le \bigvee \mathcal{I}$. -/
theorem intervalValue_le_sSup_of_mem {I_star I_α : IntervalValue} {ℐ : Set IntervalValue}
    (hmem : I_α ∈ ℐ) (hle : I_star ≤ I_α) :
    I_star ≤ sSup ℐ :=
  hle.trans (le_sSup hmem)

/-- **Lemma 3.4 (3)**: If $\mathcal{I} \subseteq \mathcal{I}_1$, then
$\bigwedge \mathcal{I}_1 \le \bigwedge \mathcal{I}$. -/
theorem intervalValue_sInf_anti {ℐ ℐ₁ : Set IntervalValue} (hsub : ℐ ⊆ ℐ₁) :
    sInf ℐ₁ ≤ sInf ℐ :=
  sInf_le_sInf hsub

/-- **Lemma 3.4 (combined)**: All three infimum/supremum laws for families
$\mathcal{I} \subseteq \mathcal{I}_1$ of interval-valued numbers. -/
theorem intervalValue_sInf_sSup_properties (I_star : IntervalValue)
    {ℐ ℐ₁ : Set IntervalValue} (hsub : ℐ ⊆ ℐ₁) :
    ((∀ J ∈ ℐ, I_star ≤ J) ↔ I_star ≤ sInf ℐ) ∧
      (∀ I_α ∈ ℐ, I_star ≤ I_α → I_star ≤ sSup ℐ) ∧
      sInf ℐ₁ ≤ sInf ℐ :=
  ⟨intervalValue_forall_le_iff_le_sInf I_star ℐ,
    fun _ hmem hle ↦ intervalValue_le_sSup_of_mem hmem hle,
    intervalValue_sInf_anti hsub⟩

/-- Characterization of $\beta \le \widetilde{SN}_x^{\beta}(y)$ via Lemma 3.4 (1):
$\beta \le \widetilde{SN}_x^{\beta}(y)$ holds iff every $e \in A$ satisfying $\beta \le F(e)(x)$
also satisfies $\beta \le F(e)(y)$. -/
theorem le_fuzzySoftBetaNbhd_apply_iff {U E : Type*} {F : E → IVFuzzySet U} {A : Set E}
    {β γ : IntervalValue} {x y : U} :
    γ ≤ fuzzySoftBetaNbhd F A β x y ↔ ∀ e ∈ A, β ≤ F e x → γ ≤ F e y := by
  rw [fuzzySoftBetaNbhd_apply, ← intervalValue_forall_le_iff_le_sInf]
  simp only [mem_image, mem_ofPred_eq, forall_exists_index, and_imp]
  constructor
  · intro h e he hβ
    exact h (F e y) (F e) e he hβ rfl rfl
  · rintro h _ _ e he hβ rfl rfl
    exact h e he hβ

/-- **Theorem 3.7**: For two interval-valued numbers $\beta_1 \le \beta_2$,
$\widetilde{SN}_x^{\beta_1} \subseteq \widetilde{SN}_x^{\beta_2}$ for every $x \in U$. -/
theorem fuzzySoftBetaNbhd_mono_beta {U E : Type*} (F : E → IVFuzzySet U) (A : Set E)
    {β₁ β₂ : IntervalValue} (hβ : β₁ ≤ β₂) (x : U) :
    fuzzySoftBetaNbhd F A β₁ x ≤ fuzzySoftBetaNbhd F A β₂ x := by
  rw [fuzzySoftBetaNbhd_def, fuzzySoftBetaNbhd_def]
  apply sInf_le_sInf
  refine image_mono fun e he ↦ ⟨he.1, hβ.trans he.2⟩

namespace IVFuzzySoftBetaCoveringSpace

variable {U E : Type*}

/-- **Definition 3.3**: Interval-valued fuzzy soft $\beta$-neighborhood
$\widetilde{SN}_x^{\beta}$ of $x \in U$ in an IFS$\beta$CAS $T = (U, F, A)_{\beta}$. -/
noncomputable def fuzzyNbhd (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) : IVFuzzySet U :=
  fuzzySoftBetaNbhd T.F T.A T.beta x

lemma fuzzyNbhd_def (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    T.fuzzyNbhd x = fuzzySoftBetaNbhd T.F T.A T.beta x := by rfl

/-- Threshold domination characterization for `T.fuzzyNbhd x y`. -/
theorem le_fuzzyNbhd_apply_iff (T : IVFuzzySoftBetaCoveringSpace U E) {γ : IntervalValue}
    {x y : U} :
    γ ≤ T.fuzzyNbhd x y ↔ ∀ e ∈ T.A, T.beta ≤ T.F e x → γ ≤ T.F e y :=
  le_fuzzySoftBetaNbhd_apply_iff

/-- If $e \in A$ satisfies $\beta \le F(e)(x)$, then $\widetilde{SN}_x^{\beta} \subseteq F(e)$. -/
theorem fuzzyNbhd_le_of_mem (T : IVFuzzySoftBetaCoveringSpace U E) {e : E} {x : U}
    (he : e ∈ T.A) (hβ : T.beta ≤ T.F e x) :
    T.fuzzyNbhd x ≤ T.F e :=
  sInf_le ⟨e, ⟨he, hβ⟩, rfl⟩

/-- **Theorem 3.5**: $\beta \le \widetilde{SN}_x^{\beta}(x)$ for all $x \in U$
in $(U, F, A)_{\beta}$. -/
theorem beta_le_fuzzyNbhd_self (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    T.beta ≤ T.fuzzyNbhd x x := by
  rw [T.le_fuzzyNbhd_apply_iff]
  exact fun _ _ hβ ↦ hβ

/-- **Theorem 3.6**: If $\beta \le \widetilde{SN}_x^{\beta}(y)$ and
$\beta \le \widetilde{SN}_y^{\beta}(z)$, then $\beta \le \widetilde{SN}_x^{\beta}(z)$. -/
theorem beta_le_fuzzyNbhd_trans (T : IVFuzzySoftBetaCoveringSpace U E) {x y z : U}
    (hxy : T.beta ≤ T.fuzzyNbhd x y) (hyz : T.beta ≤ T.fuzzyNbhd y z) :
    T.beta ≤ T.fuzzyNbhd x z := by
  rw [T.le_fuzzyNbhd_apply_iff] at hxy hyz ⊢
  exact fun e he hβx ↦ hyz e he (hxy e he hβx)

/-- **Theorem 3.7 on $T$**: Re-thresholding $T = (U, F, A)_{\beta_2}$ at
$\beta_1 \le \beta_2$ yields $\widetilde{SN}_x^{\beta_1} \subseteq \widetilde{SN}_x^{\beta_2}$. -/
theorem ofBetaLE_fuzzyNbhd_le (T : IVFuzzySoftBetaCoveringSpace U E) {β₁ : IntervalValue}
    (hβ : β₁ ≤ T.beta) (x : U) :
    (T.ofBetaLE hβ).fuzzyNbhd x ≤ T.fuzzyNbhd x := by
  rw [fuzzyNbhd_def, fuzzyNbhd_def, ofBetaLE_F, ofBetaLE_A, ofBetaLE_beta]
  exact fuzzySoftBetaNbhd_mono_beta T.F T.A hβ x

/-- **Theorem 3.8 (1)**: $\beta \le \widetilde{SN}_x^{\beta}(y)$ if and only if
$\widetilde{SN}_y^{\beta} \subseteq \widetilde{SN}_x^{\beta}$. -/
theorem beta_le_fuzzyNbhd_iff_le (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    T.beta ≤ T.fuzzyNbhd x y ↔ T.fuzzyNbhd y ≤ T.fuzzyNbhd x := by
  constructor
  · intro hxy
    rw [T.le_fuzzyNbhd_apply_iff] at hxy
    rw [fuzzyNbhd_def, fuzzyNbhd_def, fuzzySoftBetaNbhd_def, fuzzySoftBetaNbhd_def]
    apply sInf_le_sInf
    exact image_mono fun e he ↦ ⟨he.1, hxy e he.1 he.2⟩
  · intro hle
    exact (T.beta_le_fuzzyNbhd_self y).trans (hle y)

/-- **Theorem 3.8 (2)**: $\beta \le \widetilde{SN}_x^{\beta}(y)$ and
$\beta \le \widetilde{SN}_y^{\beta}(x)$ if and only if
$\widetilde{SN}_x^{\beta} = \widetilde{SN}_y^{\beta}$. -/
theorem beta_le_fuzzyNbhd_symm_iff_eq (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    (T.beta ≤ T.fuzzyNbhd x y ∧ T.beta ≤ T.fuzzyNbhd y x) ↔
      T.fuzzyNbhd x = T.fuzzyNbhd y := by
  rw [T.beta_le_fuzzyNbhd_iff_le x y, T.beta_le_fuzzyNbhd_iff_le y x, and_comm,
    ← le_antisymm_iff]

end IVFuzzySoftBetaCoveringSpace

/-! ### Section 3.2: Soft $\beta$-neighborhoods in IFS$\beta$CASs -/

/-- **Definition 3.9**: The **soft $\beta$-neighborhood**
$\overline{SN}_x^{\beta} = \{y \in U \mid \beta \le \widetilde{SN}_x^{\beta}(y)\}$ of $x \in U$. -/
def softBetaNbhd {U E : Type*} (F : E → IVFuzzySet U) (A : Set E) (β : IntervalValue)
    (x : U) : Set U :=
  (fuzzySoftBetaNbhd F A β x).weakCut β

lemma softBetaNbhd_def {U E : Type*} (F : E → IVFuzzySet U) (A : Set E) (β : IntervalValue)
    (x : U) :
    softBetaNbhd F A β x = (fuzzySoftBetaNbhd F A β x).weakCut β := by rfl

@[simp, grind =]
lemma mem_softBetaNbhd_iff {U E : Type*} {F : E → IVFuzzySet U} {A : Set E}
    {β : IntervalValue} {x y : U} :
    y ∈ softBetaNbhd F A β x ↔ β ≤ fuzzySoftBetaNbhd F A β x y := by rfl

namespace IVFuzzySoftBetaCoveringSpace

variable {U E : Type*}

/-- **Definition 3.9**: Soft $\beta$-neighborhood $\overline{SN}_x^{\beta} =
\{y \in U \mid \beta \le \widetilde{SN}_x^{\beta}(y)\}$ of $x \in U$ in $T = (U, F, A)_{\beta}$. -/
def softNbhd (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) : Set U :=
  (T.fuzzyNbhd x).weakCut T.beta

lemma softNbhd_def (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    T.softNbhd x = (T.fuzzyNbhd x).weakCut T.beta := by rfl

@[simp, grind =]
lemma mem_softNbhd_iff (T : IVFuzzySoftBetaCoveringSpace U E) {x y : U} :
    y ∈ T.softNbhd x ↔ T.beta ≤ T.fuzzyNbhd x y := by rfl

/-- **Theorem 3.10**: $x \in \overline{SN}_x^{\beta}$ for every $x \in U$. -/
theorem self_mem_softNbhd (T : IVFuzzySoftBetaCoveringSpace U E) (x : U) :
    x ∈ T.softNbhd x :=
  T.beta_le_fuzzyNbhd_self x

/-- **Theorem 3.11**: $y \in \overline{SN}_x^{\beta}$ if and only if
$\overline{SN}_y^{\beta} \subseteq \overline{SN}_x^{\beta}$. -/
theorem mem_softNbhd_iff_subset (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    y ∈ T.softNbhd x ↔ T.softNbhd y ⊆ T.softNbhd x := by
  constructor
  · intro hxy z hyz
    rw [mem_softNbhd_iff] at hxy hyz ⊢
    have hle := (T.beta_le_fuzzyNbhd_iff_le x y).mp hxy
    exact hyz.trans (hle z)
  · intro hsub
    exact hsub (T.self_mem_softNbhd y)

/-- **Theorem 3.12**: If $y \in \overline{SN}_x^{\beta}$ and
$z \in \overline{SN}_y^{\beta}$, then $z \in \overline{SN}_x^{\beta}$. -/
theorem mem_softNbhd_trans (T : IVFuzzySoftBetaCoveringSpace U E) {x y z : U}
    (hxy : y ∈ T.softNbhd x) (hyz : z ∈ T.softNbhd y) :
    z ∈ T.softNbhd x :=
  T.beta_le_fuzzyNbhd_trans hxy hyz

/-- **Theorem 3.13 (1)**: $\widetilde{SN}_y^{\beta} \subseteq
\widetilde{SN}_x^{\beta}$ if and only if $\overline{SN}_y^{\beta} \subseteq
\overline{SN}_x^{\beta}$. -/
theorem fuzzyNbhd_le_iff_softNbhd_subset (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    T.fuzzyNbhd y ≤ T.fuzzyNbhd x ↔ T.softNbhd y ⊆ T.softNbhd x := by
  rw [← T.beta_le_fuzzyNbhd_iff_le x y, ← T.mem_softNbhd_iff, T.mem_softNbhd_iff_subset]

/-- **Theorem 3.13 (2)**: $\overline{SN}_x^{\beta} =
\overline{SN}_y^{\beta}$ if and only if $\widetilde{SN}_x^{\beta} = \widetilde{SN}_y^{\beta}$. -/
theorem softNbhd_eq_iff_fuzzyNbhd_eq (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    T.softNbhd x = T.softNbhd y ↔ T.fuzzyNbhd x = T.fuzzyNbhd y := by
  rw [Subset.antisymm_iff, le_antisymm_iff, T.fuzzyNbhd_le_iff_softNbhd_subset y x,
    T.fuzzyNbhd_le_iff_softNbhd_subset x y]

/-- **Theorem 3.14 (1)**:
$\overline{SN}_x^{\beta} \cup \overline{SN}_y^{\beta} \subseteq
\overline{\widetilde{SN}_x^{\beta} \cup \widetilde{SN}_y^{\beta}}^{\beta}$. -/
theorem softNbhd_union_subset_weakCut (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    T.softNbhd x ∪ T.softNbhd y ⊆ (T.fuzzyNbhd x ⊔ T.fuzzyNbhd y).weakCut T.beta := by
  rintro z (hz | hz)
  · exact LFuzzySet.mem_weakCut_iff.mpr (hz.trans le_sup_left)
  · exact LFuzzySet.mem_weakCut_iff.mpr (hz.trans le_sup_right)

/-- **Theorem 3.14 (2)**:
$\overline{SN}_x^{\beta} \cap \overline{SN}_y^{\beta} =
\overline{\widetilde{SN}_x^{\beta} \cap \widetilde{SN}_y^{\beta}}^{\beta}$. -/
theorem softNbhd_inter_eq_weakCut (T : IVFuzzySoftBetaCoveringSpace U E) (x y : U) :
    T.softNbhd x ∩ T.softNbhd y = (T.fuzzyNbhd x ⊓ T.fuzzyNbhd y).weakCut T.beta := by
  ext z
  simp only [mem_inter_iff, mem_softNbhd_iff, LFuzzySet.mem_weakCut_iff, LFuzzySet.inf_apply,
    le_inf_iff]

/-- **Theorem 3.14 (3)**: For any index set $\Lambda$ and $x : \Lambda \to U$,
$\bigcup_{v \in \Lambda} \overline{SN}_{x_v}^{\beta} \subseteq
\overline{\bigcup_{v \in \Lambda} \widetilde{SN}_{x_v}^{\beta}}^{\beta}$. -/
theorem iUnion_softNbhd_subset_weakCut {Λ : Sort*} (T : IVFuzzySoftBetaCoveringSpace U E)
    (x : Λ → U) :
    (⋃ v : Λ, T.softNbhd (x v)) ⊆ (⨆ v : Λ, T.fuzzyNbhd (x v)).weakCut T.beta := by
  intro z hz
  rcases mem_iUnion.mp hz with ⟨v, hv⟩
  rw [LFuzzySet.mem_weakCut_iff, LFuzzySet.iSup_apply]
  exact le_iSup_of_le v hv

/-- **Theorem 3.14 (4)**: For any index set $\Lambda$ and $x : \Lambda \to U$,
$\bigcap_{v \in \Lambda} \overline{SN}_{x_v}^{\beta} =
\overline{\bigcap_{v \in \Lambda} \widetilde{SN}_{x_v}^{\beta}}^{\beta}$. -/
theorem iInter_softNbhd_eq_weakCut {Λ : Sort*} (T : IVFuzzySoftBetaCoveringSpace U E)
    (x : Λ → U) :
    (⋂ v : Λ, T.softNbhd (x v)) = (⨅ v : Λ, T.fuzzyNbhd (x v)).weakCut T.beta :=
  (LFuzzySet.weakCut_iInf (fun v ↦ T.fuzzyNbhd (x v)) T.beta).symm

/-- **Theorem 3.14 (combined)**: Binary and $\Lambda$-indexed union and
intersection weak-cut laws for soft $\beta$-neighborhoods. -/
theorem softNbhd_union_inter_laws {Λ : Sort*} (T : IVFuzzySoftBetaCoveringSpace U E)
    (x y : U) (xfam : Λ → U) :
    T.softNbhd x ∪ T.softNbhd y ⊆ (T.fuzzyNbhd x ⊔ T.fuzzyNbhd y).weakCut T.beta ∧
      T.softNbhd x ∩ T.softNbhd y = (T.fuzzyNbhd x ⊓ T.fuzzyNbhd y).weakCut T.beta ∧
      (⋃ v : Λ, T.softNbhd (xfam v)) ⊆ (⨆ v : Λ, T.fuzzyNbhd (xfam v)).weakCut T.beta ∧
      (⋂ v : Λ, T.softNbhd (xfam v)) = (⨅ v : Λ, T.fuzzyNbhd (xfam v)).weakCut T.beta :=
  ⟨T.softNbhd_union_subset_weakCut x y,
    T.softNbhd_inter_eq_weakCut x y,
    T.iUnion_softNbhd_subset_weakCut xfam,
    T.iInter_softNbhd_eq_weakCut xfam⟩

end IVFuzzySoftBetaCoveringSpace

/-! ### Example 3.15: Strict union inclusion on a concrete IFS$\beta$CAS -/

private def iv315Beta : IntervalValue :=
  ⟨⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩, by
    rw [← Subtype.coe_le_coe]; norm_num⟩

private def iv315A : IntervalValue :=
  ⟨⟨(3 : ℝ) / 10, by norm_num, by norm_num⟩, ⟨3 / 5, by norm_num, by norm_num⟩, by
    rw [← Subtype.coe_le_coe]; norm_num⟩

private def iv315B : IntervalValue :=
  ⟨⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩, ⟨11 / 20, by norm_num, by norm_num⟩, by
    rw [← Subtype.coe_le_coe]; norm_num⟩

private def example315F : Fin 2 → IVFuzzySet (Fin 3)
  | 0 => ⟨fun
      | 0 => iv315Beta
      | 1 => ⊥
      | 2 => iv315A⟩
  | 1 => ⟨fun
      | 0 => ⊥
      | 1 => iv315Beta
      | 2 => iv315B⟩

/-- **Example 3.15** (`IntervalValuedSbetaCov.tex:428-430`): Concrete IFS$\beta$CAS over
$U = \{0, 1, 2\}$ and $E = \{0, 1\}$ with $\beta = [0.5, 0.6]$, realizing
$\widetilde{SN}_0^{\beta}(2) = [0.3, 0.6]$ and $\widetilde{SN}_1^{\beta}(2) = [0.5, 0.55]$. -/
def example315Space : IVFuzzySoftBetaCoveringSpace (Fin 3) (Fin 2) where
  F := example315F
  A := univ
  beta := iv315Beta
  isBetaCovering := by
    rw [isIVFuzzySoftBetaCovering_iff]
    intro u
    have h0 : example315F 0 ≤ ⨆ e ∈ (univ : Set (Fin 2)), example315F e :=
      le_iSup₂_of_le (0 : Fin 2) (mem_univ _) le_rfl
    have h1 : example315F 1 ≤ ⨆ e ∈ (univ : Set (Fin 2)), example315F e :=
      le_iSup₂_of_le (1 : Fin 2) (mem_univ _) le_rfl
    fin_cases u
    · exact h0 0
    · exact h1 1
    · have hsup : iv315Beta ≤ example315F 0 2 ⊔ example315F 1 2 :=
        ⟨le_sup_right, le_sup_left⟩
      exact le_trans hsup (sup_le (h0 2) (h1 2))

/-- **Example 3.15** (`IntervalValuedSbetaCov.tex:428-430`): In `example315Space`,
$\widetilde{SN}_0^{\beta}(2) = [0.3, 0.6]$ and $\widetilde{SN}_1^{\beta}(2) = [0.5, 0.55]$, so
$2 \notin \overline{SN}_0^{\beta} \cup \overline{SN}_1^{\beta}$ whereas
$2 \in \overline{\widetilde{SN}_0^{\beta} \cup \widetilde{SN}_1^{\beta}}^{\beta}$; hence parts (1)
and (3) of Theorem 3.14 cannot be strengthened to equality. -/
theorem example315_strict_union_inclusion :
    (2 : Fin 3) ∉ example315Space.softNbhd 0 ∧
      (2 : Fin 3) ∉ example315Space.softNbhd 1 ∧
      (2 : Fin 3) ∈
        (example315Space.fuzzyNbhd 0 ⊔ example315Space.fuzzyNbhd 1).weakCut
          example315Space.beta ∧
      example315Space.softNbhd 0 ∪ example315Space.softNbhd 1 ≠
        (example315Space.fuzzyNbhd 0 ⊔ example315Space.fuzzyNbhd 1).weakCut
          example315Space.beta ∧
      (⋃ b : Bool, example315Space.softNbhd (bif b then 0 else 1)) ≠
        (⨆ b : Bool, example315Space.fuzzyNbhd (bif b then 0 else 1)).weakCut
          example315Space.beta := by
  have hn0 : ¬ example315Space.beta ≤ example315Space.fuzzyNbhd 0 2 := by
    intro h
    have hle : iv315Beta ≤ iv315A :=
      le_trans h ((example315Space.fuzzyNbhd_le_of_mem (mem_univ (0 : Fin 2)) le_rfl) 2)
    have hval : ((1 : ℝ) / 2) ≤ 3 / 10 := Subtype.coe_le_coe.mp hle.1
    norm_num at hval
  have hn1 : ¬ example315Space.beta ≤ example315Space.fuzzyNbhd 1 2 := by
    intro h
    have hle : iv315Beta ≤ iv315B :=
      le_trans h ((example315Space.fuzzyNbhd_le_of_mem (mem_univ (1 : Fin 2)) le_rfl) 2)
    have hval : ((3 : ℝ) / 5) ≤ 11 / 20 := Subtype.coe_le_coe.mp hle.2
    norm_num at hval
  have hfn0 : example315Space.fuzzyNbhd 0 2 = iv315A := by
    apply le_antisymm
    · exact (example315Space.fuzzyNbhd_le_of_mem (mem_univ (0 : Fin 2)) le_rfl) 2
    · rw [example315Space.le_fuzzyNbhd_apply_iff]
      intro e _ hβ
      fin_cases e
      · exact le_rfl
      · exfalso
        have hval : ((1 : ℝ) / 2) ≤ 0 := Subtype.coe_le_coe.mp hβ.1
        norm_num at hval
  have hfn1 : example315Space.fuzzyNbhd 1 2 = iv315B := by
    apply le_antisymm
    · exact (example315Space.fuzzyNbhd_le_of_mem (mem_univ (1 : Fin 2)) le_rfl) 2
    · rw [example315Space.le_fuzzyNbhd_apply_iff]
      intro e _ hβ
      fin_cases e
      · exfalso
        have hval : ((1 : ℝ) / 2) ≤ 0 := Subtype.coe_le_coe.mp hβ.1
        norm_num at hval
      · exact le_rfl
  have hmem : (2 : Fin 3) ∈
      (example315Space.fuzzyNbhd 0 ⊔ example315Space.fuzzyNbhd 1).weakCut
        example315Space.beta := by
    rw [LFuzzySet.mem_weakCut_iff, LFuzzySet.sup_apply, hfn0, hfn1]
    exact ⟨le_sup_right, le_sup_left⟩
  refine ⟨hn0, hn1, hmem, ?_, ?_⟩
  · intro heq
    have h2 : (2 : Fin 3) ∈ example315Space.softNbhd 0 ∪ example315Space.softNbhd 1 :=
      heq ▸ hmem
    rcases h2 with h2 | h2
    · exact hn0 h2
    · exact hn1 h2
  · intro heq
    have hmem' : (2 : Fin 3) ∈
        (⨆ b : Bool, example315Space.fuzzyNbhd (bif b then 0 else 1)).weakCut
          example315Space.beta := by
      rw [LFuzzySet.mem_weakCut_iff, LFuzzySet.iSup_apply]
      have ht : iv315A ≤ (⨆ b : Bool, example315Space.fuzzyNbhd (bif b then 0 else 1) 2) :=
        hfn0 ▸ le_iSup (fun b : Bool ↦ example315Space.fuzzyNbhd (bif b then 0 else 1) 2) true
      have hf : iv315B ≤ (⨆ b : Bool, example315Space.fuzzyNbhd (bif b then 0 else 1) 2) :=
        hfn1 ▸ le_iSup (fun b : Bool ↦ example315Space.fuzzyNbhd (bif b then 0 else 1) 2) false
      have hβsup : example315Space.beta ≤ iv315A ⊔ iv315B := ⟨le_sup_right, le_sup_left⟩
      exact le_trans hβsup (sup_le ht hf)
    have h2 : (2 : Fin 3) ∈ ⋃ b : Bool, example315Space.softNbhd (bif b then 0 else 1) :=
      heq ▸ hmem'
    rcases mem_iUnion.mp h2 with ⟨b, hb⟩
    cases b
    · exact hn1 hb
    · exact hn0 hb

end Papers.arxiv_2404_07230

end
