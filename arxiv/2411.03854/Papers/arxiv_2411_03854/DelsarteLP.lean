module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2411_03854.Defs

import PaperLib.Analysis.Fourier.CyclicPlancherel
import PaperLib.Analysis.Fourier.Delsarte
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03854.AutoCorrAveraging

/-!
# Section 2: Cayley Graphs, Delsarte LP Parameters, Duality, and Tiling Bounds

Section 2 (`L453–649`) of Kiss, Londner, Matolcsi, and Somlai (`arXiv:2411.03854`, *Discrete
Analysis* 2025:18, DOI: `10.19086/da.144131`).
* Source: `Final_version.tex` (`arXiv:2411.03854`, L453–649).
* Errata: None.
-/

public section
open scoped BigOperators Pointwise
namespace Papers.arxiv_2411_03854
open Matrix

section PrivateHelpers
private lemma setRealWeight_nonneg {M : ℕ} (S : Finset (ZMod M)) (z : ZMod M) :
    0 ≤ ZMod.setRealWeight S z := by rw [ZMod.setRealWeight_apply]; split_ifs <;> positivity
variable {M : ℕ} [NeZero M]
private lemma isStepFun_singleton_zero :
    ZMod.IsStepFun M (ZMod.setRealWeight ({0} : Finset (ZMod M))) :=
  gcdStratum_self_eq_singleton_zero (M := M) ▸ ZMod.isStepFun_setRealWeight_gcdStratum M M
private lemma gcd_natCast_divisor_val {d : ℕ} (hd : d ∈ M.divisors) :
    Nat.gcd (d : ZMod M).val M = d := by
  have h := Nat.dvd_of_mem_divisors hd
  rcases (Nat.le_of_dvd (NeZero.pos M) h).eq_or_lt with rfl | hlt <;>
    [simp; rw [ZMod.val_natCast_of_lt hlt, Nat.gcd_eq_left h]]
private lemma zmod_eq_zero_of_gcd_eq_self {y : ZMod M} (hy : Nat.gcd y.val M = M) : y = 0 :=
  ZMod.val_injective M <| by
    simpa using Nat.eq_zero_of_dvd_of_lt (hy.symm.dvd.trans (Nat.gcd_dvd_left y.val M)) y.val_lt
private lemma nonempty_of_card_mul {A B : Finset (ZMod M)} (h : A.card * B.card = M) :
    A.Nonempty ∧ B.Nonempty := have h0 := mul_ne_zero_iff.mp (h.symm ▸ NeZero.ne M)
  ⟨Finset.card_ne_zero.mp h0.1, Finset.card_ne_zero.mp h0.2⟩
private lemma unitMul_mem_iff {S : Set (ZMod M)} (hS : ZMod.IsStepClosed M S)
    (u : (ZMod M)ˣ) (z : ZMod M) : (u : ZMod M) * z ∈ S ↔ z ∈ S :=
  ⟨fun h ↦ by simpa [← mul_assoc] using (ZMod.isStepClosed_iff_forall_unitMul M S).mp hS u⁻¹ _ h,
    (ZMod.isStepClosed_iff_forall_unitMul M S).mp hS u z⟩
private lemma dftReal_zero_eq_sum (f : ZMod M → ℝ) : ZMod.dftReal M f 0 = ∑ z : ZMod M, f z := by
  simp [ZMod.dftReal_apply, ZMod.dft_apply_zero, Complex.re_sum]
private lemma realDftRe_eq_dftReal (f : ZMod M → ℝ) (γ : AddChar (ZMod M) ℂ) :
    AddChar.realDftRe f γ = ZMod.dftReal M f (-((ZMod.stdAddCharEquiv M).symm γ)) := by
  rw [ZMod.dftReal_apply, ZMod.dft_eq_addCharDft, AddChar.realDftRe_apply]
  dsimp only [Function.comp_def]
  rw [AddChar.dft_ofReal_eq_realDft_neg, map_neg, neg_neg, AddEquiv.apply_symm_apply]
private lemma dftReal_eq_sum_re (f : ZMod M → ℝ) (ξ : ZMod M) :
    ZMod.dftReal M f ξ = ∑ z : ZMod M, (ZMod.stdAddChar (-(z * ξ)) : ℂ).re * f z := by
  simp [ZMod.dftReal_apply, ZMod.dft_apply, Complex.re_sum, smul_eq_mul, Complex.mul_re]
private lemma dftReal_smul (c : ℝ) (f : ZMod M → ℝ) (ξ : ZMod M) : ZMod.dftReal M (c • f) ξ =
    c * ZMod.dftReal M f ξ := by
  simp only [dftReal_eq_sum_re, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
private lemma dftReal_unitAverage (f : ZMod M → ℝ) (ξ : ZMod M) :
    ZMod.dftReal M (ZMod.unitAverage M f) ξ =
      (M.totient : ℝ)⁻¹ * ∑ u : (ZMod M)ˣ, ZMod.dftReal M f ((u : ZMod M) * ξ) := by
  simp [ZMod.dftReal_apply, ZMod.dft_unitAverage, Complex.re_sum]
private lemma dftReal_setRealWeight_singleton_zero (ξ : ZMod M) :
    ZMod.dftReal M (ZMod.setRealWeight ({0} : Finset (ZMod M))) ξ = 1 := by
  simp [ZMod.dftReal_apply, ZMod.dft_apply, ZMod.setRealWeight_apply]
private lemma sum_dftReal_eq_mul_zero {f : ZMod M → ℝ} (hf : ZMod.IsStepFun M f) :
    ∑ ξ : ZMod M, ZMod.dftReal M f ξ = (M : ℝ) * f 0 := by
  rw [← dftReal_zero_eq_sum, ZMod.dftReal_dftReal_of_isStepFun f hf, Pi.smul_apply, smul_eq_mul]
private lemma setAutoCorrAvg_dftReal_nonneg (A : Finset (ZMod M)) (ξ : ZMod M) :
    0 ≤ ZMod.dftReal M (setAutoCorrAvg M A) ξ := ZMod.dftReal_apply M _ ξ ▸
  (isNonnegReal_iff.mp (dft_setAutoCorrAvg_isNonnegReal A ξ)).1
end PrivateHelpers

/-! ### Section 2.1: Divisor Classes $Div^\ast(A)$ and Sands's Theorem -/

section SandsTheorem
/-- Union of step classes $Div^\ast(A) := \bigcup_{d \in Div(A)} R_d$. -/
def divSetStar (M : ℕ) [NeZero M] (A : Finset (ZMod M)) : Finset (ZMod M) :=
  (ZMod.divSet A).biUnion fun d ↦ ZMod.gcdStratum M d
/-- Definitional formula for `divSetStar`. -/
theorem divSetStar_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    divSetStar M A = (ZMod.divSet A).biUnion fun d ↦ ZMod.gcdStratum M d := by rfl
section
variable {M : ℕ} [NeZero M]
/-- Membership in `divSetStar`: $z \in Div^\ast(A)$ iff $\gcd(\mathrm{val}(z), M) \in Div(A)$. -/
@[simp, grind =] theorem mem_divSetStar_iff {A : Finset (ZMod M)} {z : ZMod M} :
    z ∈ divSetStar M A ↔ Nat.gcd z.val M ∈ ZMod.divSet A := by simp [divSetStar_def]
/-- For nonempty $A$, $0 \in Div^\ast(A)$. -/
theorem zero_mem_divSetStar {A : Finset (ZMod M)} (hA : A.Nonempty) :
    (0 : ZMod M) ∈ divSetStar M A := by simp [ZMod.self_mem_divSet_of_nonempty hA]
/-- Every `divSetStar M A` is step-closed. -/
theorem isStepClosed_divSetStar (A : Finset (ZMod M)) :
    ZMod.IsStepClosed M (divSetStar M A : Set (ZMod M)) :=
  ZMod.isStepClosed_iff.mpr fun _ _ h hx ↦ by simpa [mem_divSetStar_iff, h] using hx
/-- Every difference $a - a'$ ($a, a' \in A$) lies in $Div^\ast(A)$. -/
theorem sub_mem_divSetStar {A : Finset (ZMod M)} {a a' : ZMod M} (ha : a ∈ A) (ha' : a' ∈ A) :
    a - a' ∈ divSetStar M A :=
  mem_divSetStar_iff.mpr <| ZMod.mem_divSet_iff.mpr ⟨a, ha, a', ha', rfl⟩
/-- When $H$ is step-closed, $Div^\ast(A) \subseteq H$ iff all differences in $A$ lie in $H$. -/
theorem divSetStar_subset_iff_of_isStepClosed {A H : Finset (ZMod M)}
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) :
    divSetStar M A ⊆ H ↔ ∀ a ∈ A, ∀ a' ∈ A, a - a' ∈ H := by
  refine ⟨fun h a ha a' ha' ↦ h (sub_mem_divSetStar ha ha'), fun h _ hz ↦ ?_⟩
  obtain ⟨a, ha, a', ha', hgcd⟩ := ZMod.mem_divSet_iff.mp (mem_divSetStar_iff.mp hz)
  exact ZMod.isStepClosed_iff.mp hH hgcd (h a ha a' ha')
/-- **Sands's Tiling Theorem**: $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ is a tiling iff
$|A|\,|B| = M$ and $Div^\ast(A) \cap Div^\ast(B) = \{0\}$. -/
theorem sands_tiling_iff (A B : Finset (ZMod M)) :
    ZMod.IsTiling A B ↔ A.card * B.card = M ∧ divSetStar M A ∩ divSetStar M B = {0} := by
  rw [ZMod.isTiling_iff_card_mul_and_divSet_inter]
  refine and_congr_right fun hc ↦ ?_; obtain ⟨hA, hB⟩ := nonempty_of_card_mul hc
  have h0 : M ∈ ZMod.divSet A ∩ ZMod.divSet B := Finset.mem_inter.mpr
    ⟨ZMod.self_mem_divSet_of_nonempty hA, ZMod.self_mem_divSet_of_nonempty hB⟩
  refine ⟨fun hi ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨by simpa using h0, fun z hz ↦
    zmod_eq_zero_of_gcd_eq_self (Finset.mem_singleton.mp (hi ▸ by simpa using hz))⟩,
    fun hi ↦ Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx ↦ ?_⟩⟩
  have hxM := ZMod.dvd_of_mem_divSetAt (Finset.mem_inter.mp hx).1
  exact Nat.dvd_antisymm hxM ((ZMod.natCast_eq_zero_iff x M).mp <| Finset.mem_singleton.mp <|
    hi ▸ by simpa only [Finset.mem_inter, mem_divSetStar_iff,
      gcd_natCast_divisor_val (Nat.mem_divisors.mpr ⟨hxM, NeZero.ne M⟩)] using hx)
end
end SandsTheorem

/-! ### Section 2.2: Standard Complements, Cayley Graphs, and Clique Bounds -/

section CayleyGraphs
/-- Standard complement $H' := (\mathbb{Z}/M\mathbb{Z} \setminus H) \cup \{0\}$. -/
def standardComplement (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : Finset (ZMod M) :=
  insert 0 (Finset.univ \ H)
/-- Definitional formula for `standardComplement`. -/
theorem standardComplement_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    standardComplement M H = insert 0 (Finset.univ \ H) := by rfl
/-- $0$ always belongs to `standardComplement M H`. -/
theorem zero_mem_standardComplement (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    (0 : ZMod M) ∈ standardComplement M H := by simp [standardComplement_def]
/-- Symmetrized Cayley graph $\Gamma_H$ on $\mathbb{Z}/M\mathbb{Z}$. -/
def cayleyGraph (M : ℕ) (H : Finset (ZMod M)) : SimpleGraph (ZMod M) where
  Adj x y := x ≠ y ∧ (x - y ∈ H ∨ y - x ∈ H)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩
/-- Adjacency characterization for `cayleyGraph`. -/
@[simp, grind =] theorem cayleyGraph_adj_iff {M : ℕ} {H : Finset (ZMod M)} {x y : ZMod M} :
    (cayleyGraph M H).Adj x y ↔ x ≠ y ∧ (x - y ∈ H ∨ y - x ∈ H) := by rfl
/-- The Cayley graph $\Gamma_A := \Gamma_{Div^\ast(A)}$. -/
def setCayleyGraph (M : ℕ) [NeZero M] (A : Finset (ZMod M)) : SimpleGraph (ZMod M) :=
  cayleyGraph M (divSetStar M A)
/-- Definitional formula for `setCayleyGraph`. -/
theorem setCayleyGraph_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    setCayleyGraph M A = cayleyGraph M (divSetStar M A) := by rfl
/-- Clique number $\omega(H)$ of $\Gamma_H$. -/
noncomputable def cliqueNumH (M : ℕ) (H : Finset (ZMod M)) : ℕ := (cayleyGraph M H).cliqueNum
/-- Definitional formula for `cliqueNumH`. -/
theorem cliqueNumH_def (M : ℕ) (H : Finset (ZMod M)) :
    cliqueNumH M H = (cayleyGraph M H).cliqueNum := by rfl
section
variable {M : ℕ} [NeZero M]
/-- Membership characterization for `standardComplement`. -/
@[simp, grind =] theorem mem_standardComplement_iff {H : Finset (ZMod M)} {z : ZMod M} :
    z ∈ standardComplement M H ↔ z = 0 ∨ z ∉ H := by simp [standardComplement_def]
/-- Taking the standard complement twice recovers $H$ whenever $0 \in H$. -/
theorem standardComplement_standardComplement {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H) :
    standardComplement M (standardComplement M H) = H := by
  ext z; by_cases hz : z = 0 <;> simp [hz, h0]
/-- Standard complement preserves step-closedness. -/
theorem isStepClosed_standardComplement {H : Finset (ZMod M)}
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) :
    ZMod.IsStepClosed M (standardComplement M H : Set (ZMod M)) :=
  ZMod.isStepClosed_iff.mpr fun _ _ hg hx ↦ by
    simp only [Finset.mem_coe, mem_standardComplement_iff] at hx ⊢
    exact hx.elim (fun h0 ↦ Or.inl (zmod_eq_zero_of_gcd_eq_self (by simpa [h0] using hg.symm)))
      fun hxH ↦ Or.inr fun hyH ↦ hxH (ZMod.isStepClosed_iff.mp hH hg.symm hyH)
/-- When $H$ is step-closed, adjacency in `cayleyGraph M H` reduces to
$x \ne y \land x - y \in H$. -/
theorem cayleyGraph_adj_iff_of_isStepClosed {H : Finset (ZMod M)}
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) {x y : ZMod M} :
    (cayleyGraph M H).Adj x y ↔ x ≠ y ∧ x - y ∈ H :=
  ⟨fun h ↦ ⟨h.1, h.2.elim id fun hyx ↦ by
    simpa [neg_sub] using (unitMul_mem_iff hH (-1) _).mpr hyx⟩, fun h ↦ ⟨h.1, Or.inl h.2⟩⟩
private lemma isClique_of_divSetStar_subset {A H : Finset (ZMod M)}
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) (hAH : divSetStar M A ⊆ H) :
    (cayleyGraph M H).IsClique A := fun _ ha₁ _ ha₂ hne ↦
  (cayleyGraph_adj_iff_of_isStepClosed hH).mpr ⟨hne, hAH (sub_mem_divSetStar ha₁ ha₂)⟩
private lemma divSetStar_subset_of_isClique {A H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) (hcl : (cayleyGraph M H).IsClique A) :
    divSetStar M A ⊆ H := (divSetStar_subset_iff_of_isStepClosed hH).mpr fun a₁ ha₁ a₂ ha₂ ↦
  if h : a₁ = a₂ then h ▸ by simpa using h0 else
    ((cayleyGraph_adj_iff_of_isStepClosed hH).mp (hcl ha₁ ha₂ h)).2
/-- **Independent-Set Tiling Characterization**: $A$ tiles $\mathbb{Z}/M\mathbb{Z}$
iff $|A| \mid M$ and $\Gamma_A$ has an independent set $B$ of size $M / |A|$. -/
theorem isTiling_iff_exists_indepSet_setCayleyGraph (A : Finset (ZMod M)) :
    (∃ B : Finset (ZMod M), ZMod.IsTiling A B) ↔
      A.card ∣ M ∧ ∃ B : Finset (ZMod M), (setCayleyGraph M A).IsNIndepSet (M / A.card) B := by
  refine ⟨fun ⟨B, hAB⟩ ↦ ?_, fun ⟨hdvd, B, hB⟩ ↦ ⟨B, (sands_tiling_iff A B).mpr ?_⟩⟩
  · have hm := hAB.card_mul_card
    refine ⟨⟨B.card, hm.symm⟩, B, fun _ hb₁ _ hb₂ hne hadj ↦ hne <| sub_eq_zero.mp ?_,
      Nat.eq_div_of_mul_eq_right (nonempty_of_card_mul hm).1.card_pos.ne' hm⟩
    exact Finset.mem_singleton.mp (((sands_tiling_iff A B).mp hAB).2 ▸ Finset.mem_inter.mpr
      ⟨((cayleyGraph_adj_iff_of_isStepClosed (isStepClosed_divSetStar A)).mp
        (setCayleyGraph_def M A ▸ hadj)).2, sub_mem_divSetStar hb₁ hb₂⟩)
  · have hm : A.card * B.card = M := by rw [hB.card_eq, Nat.mul_div_cancel' hdvd]
    obtain ⟨hA, hBne⟩ := nonempty_of_card_mul hm
    refine ⟨hm, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr
      ⟨zero_mem_divSetStar hA, zero_mem_divSetStar hBne⟩, fun z hz ↦ by_contra fun hz0 ↦ ?_⟩⟩
    obtain ⟨b₁, hb₁, b₂, hb₂, hg⟩ :=
      ZMod.mem_divSet_iff.mp (mem_divSetStar_iff.mp (Finset.mem_inter.mp hz).2)
    have hne : b₁ ≠ b₂ := fun h ↦ hz0 <| zmod_eq_zero_of_gcd_eq_self (by simpa [h] using hg.symm)
    exact hB.isIndepSet hb₁ hb₂ hne ((cayleyGraph_adj_iff_of_isStepClosed
      (isStepClosed_divSetStar A)).mpr ⟨hne, by
        simpa [mem_divSetStar_iff, hg] using (Finset.mem_inter.mp hz).1⟩)
/-- For any step-closed $H \subseteq \mathbb{Z}/M\mathbb{Z}$, $\omega(H)\,\omega(H') \le M$. -/
theorem cliqueNumH_mul_cliqueNumH_standardComplement_le {H : Finset (ZMod M)}
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) :
    cliqueNumH M H * cliqueNumH M (standardComplement M H) ≤ M := by
  obtain ⟨A, hA⟩ := (cayleyGraph M H).exists_isNClique_cliqueNum
  obtain ⟨B, hB⟩ := (cayleyGraph M (standardComplement M H)).exists_isNClique_cliqueNum
  have hinj : Set.InjOn (fun p : ZMod M × ZMod M ↦ p.1 + p.2) (A ×ˢ B : Finset _) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hs; simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    suffices a₁ = a₂ by subst this; exact Prod.ext rfl (add_left_cancel hs)
    by_contra hne
    have h1 := ((cayleyGraph_adj_iff_of_isStepClosed hH).mp (hA.isClique h₁.1 h₂.1 hne)).2
    have h2 := ((cayleyGraph_adj_iff_of_isStepClosed (isStepClosed_standardComplement hH)).mp
      (hB.isClique h₂.2 h₁.2 fun e ↦ hne (sub_eq_zero.mp (by linear_combination hs + e)))).2
    exact (mem_standardComplement_iff.mp ((show a₁ - a₂ = b₂ - b₁ by linear_combination hs) ▸
      h2)).resolve_left (sub_ne_zero.mpr hne) h1
  simpa [cliqueNumH_def, hA.card_eq, hB.card_eq, Finset.card_image_of_injOn hinj, ZMod.card M]
    using Finset.card_le_univ ((A ×ˢ B).image fun p : ZMod M × ZMod M ↦ p.1 + p.2)
/-- **Proposition `cl3`**: for step-closed $H$ with $0 \in H$, there exists a tiling
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with $Div^\ast(A) \subseteq H$ and
$Div^\ast(B) \subseteq H'$ iff $\omega(H)\,\omega(H') = M$. -/
theorem exists_isTiling_divSetStar_subset_iff_cliqueNum_mul_eq {H : Finset (ZMod M)}
    (h0 : (0 : ZMod M) ∈ H) (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) :
    (∃ A B : Finset (ZMod M),
        ZMod.IsTiling A B ∧ divSetStar M A ⊆ H ∧ divSetStar M B ⊆ standardComplement M H) ↔
      cliqueNumH M H * cliqueNumH M (standardComplement M H) = M := by
  have hH' := isStepClosed_standardComplement hH
  refine ⟨fun ⟨A, B, hAB, hAH, hBH'⟩ ↦ le_antisymm
    (cliqueNumH_mul_cliqueNumH_standardComplement_le hH) (hAB.card_mul_card.symm.le.trans <|
      Nat.mul_le_mul (isClique_of_divSetStar_subset hH hAH).card_le_cliqueNum
        (isClique_of_divSetStar_subset hH' hBH').card_le_cliqueNum), fun heq ↦ ?_⟩
  obtain ⟨A, hA⟩ := (cayleyGraph M H).exists_isNClique_cliqueNum
  obtain ⟨B, hB⟩ := (cayleyGraph M (standardComplement M H)).exists_isNClique_cliqueNum
  have hm : A.card * B.card = M := by simpa [cliqueNumH_def, hA.card_eq, hB.card_eq] using heq
  have hAH := divSetStar_subset_of_isClique h0 hH hA.isClique
  have hBH' := divSetStar_subset_of_isClique (zero_mem_standardComplement M H) hH' hB.isClique
  obtain ⟨hAne, hBne⟩ := nonempty_of_card_mul hm
  exact ⟨A, B, (sands_tiling_iff A B).mpr ⟨hm, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_inter.mpr ⟨zero_mem_divSetStar hAne, zero_mem_divSetStar hBne⟩, fun z hz ↦
      (mem_standardComplement_iff.mp (hBH' (Finset.mem_inter.mp hz).2)).resolve_right
        (not_not.mpr (hAH (Finset.mem_inter.mp hz).1))⟩⟩, hAH, hBH'⟩
end
end CayleyGraphs

/-! ### Section 2.3: Delsarte LP Parameters, Monotonicity, and Duality -/

section DelsarteLP
/-- Admissibility for $D^+(H)$. -/
def IsDPlusAdmissible (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (h : ZMod M → ℝ) : Prop :=
  ZMod.IsStepFun M h ∧ h 0 = 1 ∧ (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧
    (∀ z ∈ H, 0 ≤ h z) ∧ ∀ z, z ∉ H → h z = 0
/-- Definitional formula for `IsDPlusAdmissible`. -/
theorem isDPlusAdmissible_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (h : ZMod M → ℝ) :
    IsDPlusAdmissible M H h = (ZMod.IsStepFun M h ∧ h 0 = 1 ∧ (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧
      (∀ z ∈ H, 0 ≤ h z) ∧ ∀ z, z ∉ H → h z = 0) := by rfl
/-- Logical equivalence unfolding `IsDPlusAdmissible`. -/
@[simp, grind =] theorem isDPlusAdmissible_iff {M : ℕ} [NeZero M] {H : Finset (ZMod M)}
    {h : ZMod M → ℝ} : IsDPlusAdmissible M H h ↔ ZMod.IsStepFun M h ∧ h 0 = 1 ∧
      (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧ (∀ z ∈ H, 0 ≤ h z) ∧ ∀ z, z ∉ H → h z = 0 := by rfl
/-- Admissibility for $D^-(H)$. -/
def IsDMinusAdmissible (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (h : ZMod M → ℝ) : Prop :=
  ZMod.IsStepFun M h ∧ h 0 = 1 ∧ (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧ ∀ z, z ∉ H → h z ≤ 0
/-- Definitional formula for `IsDMinusAdmissible`. -/
theorem isDMinusAdmissible_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (h : ZMod M → ℝ) :
    IsDMinusAdmissible M H h = (ZMod.IsStepFun M h ∧ h 0 = 1 ∧
      (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧ ∀ z, z ∉ H → h z ≤ 0) := by rfl
/-- Logical equivalence unfolding `IsDMinusAdmissible`. -/
@[simp, grind =] theorem isDMinusAdmissible_iff {M : ℕ} [NeZero M] {H : Finset (ZMod M)}
    {h : ZMod M → ℝ} : IsDMinusAdmissible M H h ↔ ZMod.IsStepFun M h ∧ h 0 = 1 ∧
      (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧ ∀ z, z ∉ H → h z ≤ 0 := by rfl
/-- Admissibility for $D^{\delta+}(H)$. -/
def IsDDeltaPlusAdmissible (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ)
    (h : ZMod M → ℝ) : Prop := ZMod.IsStepFun M h ∧ h 0 = 1 ∧ (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧
  (∀ z ∈ H, δ ≤ h z) ∧ ∀ z, z ∉ H → h z = 0
/-- Definitional formula for `IsDDeltaPlusAdmissible`. -/
theorem isDDeltaPlusAdmissible_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ)
    (h : ZMod M → ℝ) : IsDDeltaPlusAdmissible M H δ h = (ZMod.IsStepFun M h ∧ h 0 = 1 ∧
      (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧ (∀ z ∈ H, δ ≤ h z) ∧ ∀ z, z ∉ H → h z = 0) := by rfl
/-- Logical equivalence unfolding `IsDDeltaPlusAdmissible`. -/
@[simp, grind =] theorem isDDeltaPlusAdmissible_iff {M : ℕ} [NeZero M] {H : Finset (ZMod M)}
    {δ : ℝ} {h : ZMod M → ℝ} : IsDDeltaPlusAdmissible M H δ h ↔ ZMod.IsStepFun M h ∧ h 0 = 1 ∧
      (∀ ξ, 0 ≤ ZMod.dftReal M h ξ) ∧ (∀ z ∈ H, δ ≤ h z) ∧ ∀ z, z ∉ H → h z = 0 := by rfl
/-- Delsarte LP parameter $D^+(H)$. -/
noncomputable def delsartePlus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : ℝ :=
  sSup { s : ℝ | ∃ h : ZMod M → ℝ, IsDPlusAdmissible M H h ∧ ∑ z : ZMod M, h z = s }
/-- Definitional formula for `delsartePlus`. -/
theorem delsartePlus_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : delsartePlus M H =
    sSup { s : ℝ | ∃ h : ZMod M → ℝ, IsDPlusAdmissible M H h ∧ ∑ z : ZMod M, h z = s } := by rfl
/-- Delsarte LP parameter $D^-(H)$. -/
noncomputable def delsarteMinus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : ℝ :=
  sSup { s : ℝ | ∃ h : ZMod M → ℝ, IsDMinusAdmissible M H h ∧ ∑ z : ZMod M, h z = s }
/-- Definitional formula for `delsarteMinus`. -/
theorem delsarteMinus_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : delsarteMinus M H =
    sSup { s : ℝ | ∃ h : ZMod M → ℝ, IsDMinusAdmissible M H h ∧ ∑ z : ZMod M, h z = s } := by rfl
/-- Delsarte LP parameter $D^{\delta+}(H)$. -/
noncomputable def delsarteDeltaPlus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ) : ℝ :=
  sSup { s : ℝ | ∃ h : ZMod M → ℝ, IsDDeltaPlusAdmissible M H δ h ∧ ∑ z : ZMod M, h z = s }
/-- Definitional formula for `delsarteDeltaPlus`. -/
theorem delsarteDeltaPlus_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ) :
    delsarteDeltaPlus M H δ = sSup { s : ℝ | ∃ h : ZMod M → ℝ,
      IsDDeltaPlusAdmissible M H δ h ∧ ∑ z : ZMod M, h z = s } := by rfl
/-- Reciprocal parameter $\lambda^+(H) := 1 / D^+(H)$. -/
noncomputable def lambdaPlus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : ℝ := (delsartePlus M H)⁻¹
/-- Definitional formula for `lambdaPlus`. -/
theorem lambdaPlus_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    lambdaPlus M H = (delsartePlus M H)⁻¹ := by rfl
/-- Reciprocal parameter $\lambda^-(H) := 1 / D^-(H)$. -/
noncomputable def lambdaMinus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) : ℝ :=
  (delsarteMinus M H)⁻¹
/-- Definitional formula for `lambdaMinus`. -/
theorem lambdaMinus_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    lambdaMinus M H = (delsarteMinus M H)⁻¹ := by rfl
/-- Reciprocal parameter $\lambda^{\delta+}(H) := 1 / D^{\delta+}(H)$. -/
noncomputable def lambdaDeltaPlus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ) : ℝ :=
  (delsarteDeltaPlus M H δ)⁻¹
/-- Definitional formula for `lambdaDeltaPlus`. -/
theorem lambdaDeltaPlus_def (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ) :
    lambdaDeltaPlus M H δ = (delsarteDeltaPlus M H δ)⁻¹ := by rfl
private lemma isDMinus_of_isDPlus {M : ℕ} [NeZero M] {H : Finset (ZMod M)} {h : ZMod M → ℝ}
    (hh : IsDPlusAdmissible M H h) : IsDMinusAdmissible M H h :=
  ⟨hh.1, hh.2.1, hh.2.2.1, fun z hz ↦ (hh.2.2.2.2 z hz).le⟩
private lemma sum_le_card_of_isDMinus {M : ℕ} [NeZero M] {H : Finset (ZMod M)} {h : ZMod M → ℝ}
    (hh : IsDMinusAdmissible M H h) : ∑ z : ZMod M, h z ≤ (M : ℝ) := by
  have h0 := Finset.single_le_sum (fun ξ _ ↦ hh.2.2.1 ξ) (Finset.mem_univ (0 : ZMod M))
  rw [dftReal_zero_eq_sum, sum_dftReal_eq_mul_zero hh.1, hh.2.1, mul_one] at h0; exact h0
/-- The objective set defining $D^-(H)$ is bounded above by $M$. -/
theorem bddAbove_delsarteMinus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    BddAbove { s : ℝ | ∃ h : ZMod M → ℝ, IsDMinusAdmissible M H h ∧ ∑ z : ZMod M, h z = s } :=
  ⟨(M : ℝ), fun _ ⟨_, hh, hs⟩ ↦ hs ▸ sum_le_card_of_isDMinus hh⟩
/-- The objective set defining $D^+(H)$ is bounded above by $M$. -/
theorem bddAbove_delsartePlus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    BddAbove { s : ℝ | ∃ h : ZMod M → ℝ, IsDPlusAdmissible M H h ∧ ∑ z : ZMod M, h z = s } :=
  ⟨(M : ℝ), fun _ ⟨_, hh, hs⟩ ↦ hs ▸ sum_le_card_of_isDMinus (isDMinus_of_isDPlus hh)⟩
/-- The objective set defining $D^{\delta+}(H)$ is bounded above by $M$. -/
theorem bddAbove_delsarteDeltaPlus (M : ℕ) [NeZero M] (H : Finset (ZMod M)) (δ : ℝ) : BddAbove
    { s : ℝ | ∃ h : ZMod M → ℝ, IsDDeltaPlusAdmissible M H δ h ∧ ∑ z : ZMod M, h z = s } :=
  ⟨(M : ℝ), fun _ ⟨_, hh, hs⟩ ↦ hs ▸
    sum_le_card_of_isDMinus ⟨hh.1, hh.2.1, hh.2.2.1, fun z hz ↦ (hh.2.2.2.2 z hz).le⟩⟩
section
variable {M : ℕ} [NeZero M]
private lemma isDPlusAdmissible_singleton_zero {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H) :
    IsDPlusAdmissible M H (ZMod.setRealWeight ({0} : Finset (ZMod M))) :=
  ⟨isStepFun_singleton_zero, by simp [ZMod.setRealWeight_apply],
    fun _ ↦ by rw [dftReal_setRealWeight_singleton_zero]; positivity,
    fun z _ ↦ setRealWeight_nonneg {0} z,
    fun z hz ↦ by simp [ZMod.setRealWeight_apply, show z ≠ 0 from fun h ↦ hz (h ▸ h0)]⟩
private lemma le_delsartePlus {H : Finset (ZMod M)} {h : ZMod M → ℝ}
    (hh : IsDPlusAdmissible M H h) : ∑ z : ZMod M, h z ≤ delsartePlus M H :=
  (delsartePlus_def M H).symm ▸ le_csSup (bddAbove_delsartePlus M H) ⟨h, hh, rfl⟩
private lemma le_delsarteMinus {H : Finset (ZMod M)} {h : ZMod M → ℝ}
    (hh : IsDMinusAdmissible M H h) : ∑ z : ZMod M, h z ≤ delsarteMinus M H :=
  (delsarteMinus_def M H).symm ▸ le_csSup (bddAbove_delsarteMinus M H) ⟨h, hh, rfl⟩
/-- When $0 \in H$, $1 \le D^+(H)$. -/
theorem one_le_delsartePlus {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H) :
    1 ≤ delsartePlus M H := by
  simpa [ZMod.sum_setRealWeight] using le_delsartePlus (isDPlusAdmissible_singleton_zero h0)
/-- When $0 \in H$, $1 \le D^-(H)$. -/
theorem one_le_delsarteMinus {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H) :
    1 ≤ delsarteMinus M H := by
  simpa [ZMod.sum_setRealWeight] using
    le_delsarteMinus (isDMinus_of_isDPlus (isDPlusAdmissible_singleton_zero h0))
private lemma sSup_adm_le {P Q : (ZMod M → ℝ) → Prop} (hPQ : ∀ h, P h → Q h)
    (hQbdd : BddAbove { s : ℝ | ∃ h, Q h ∧ ∑ z : ZMod M, h z = s })
    (hQnn : ∀ h, Q h → 0 ≤ ∑ z : ZMod M, h z) :
    sSup { s : ℝ | ∃ h, P h ∧ ∑ z : ZMod M, h z = s } ≤
      sSup { s : ℝ | ∃ h, Q h ∧ ∑ z : ZMod M, h z = s } :=
  Real.sSup_le (fun _ ⟨h, hh, hs⟩ ↦ hs ▸ le_csSup hQbdd ⟨h, hPQ h hh, rfl⟩)
    (Real.sSup_nonneg fun _ ⟨h, hh, hs⟩ ↦ hs ▸ hQnn h hh)
/-- **Proposition `dmon` (part 1)**: for $\delta > 0$, $D^{\delta+}(H) \le D^+(H)$. -/
theorem delsarteDeltaPlus_le_delsartePlus {H : Finset (ZMod M)} {δ : ℝ} (hδ : 0 < δ) :
    delsarteDeltaPlus M H δ ≤ delsartePlus M H :=
  sSup_adm_le (fun _ hh ↦ ⟨hh.1, hh.2.1, hh.2.2.1, fun z hz ↦ hδ.le.trans (hh.2.2.2.1 z hz),
    hh.2.2.2.2⟩) (bddAbove_delsartePlus M H) fun h hh ↦ dftReal_zero_eq_sum h ▸ hh.2.2.1 0
/-- **Proposition `dmon` (part 2)**: $D^+(H) \le D^-(H)$. -/
theorem delsartePlus_le_delsarteMinus (H : Finset (ZMod M)) :
    delsartePlus M H ≤ delsarteMinus M H :=
  sSup_adm_le (fun _ ↦ isDMinus_of_isDPlus) (bddAbove_delsarteMinus M H)
    fun h hh ↦ dftReal_zero_eq_sum h ▸ hh.2.2.1 0
private lemma setAutoCorrAvg_eq_zero_of_notMem_divSetStar {A : Finset (ZMod M)} {z : ZMod M}
    (hz : z ∉ divSetStar M A) : setAutoCorrAvg M A z = 0 := by
  rw [setAutoCorrAvg_apply, ZMod.unitAverage_apply, Finset.sum_eq_zero fun u _ ↦ ?_, mul_zero]
  rw [setAutoCorrUnavg_apply, ZMod.realConv_apply, Finset.sum_eq_zero fun y _ ↦ ?_, mul_zero]
  simp only [ZMod.setRealWeight_apply]; split_ifs with h1 h2
  · obtain ⟨y', hy'A, hy'eq⟩ := Finset.mem_neg.mp h2
    exact absurd ((unitMul_mem_iff (isStepClosed_divSetStar A) u z).mp <| (show (u : ZMod M) * z =
      y - y' by linear_combination -hy'eq) ▸ sub_mem_divSetStar h1 hy'A) hz
  all_goals simp only [mul_zero, zero_mul]
/-- **Proposition `dmon` (part 3)**: for step-closed $H$ with $0 \in H$,
$\omega(H) \le D^+(H)$. -/
theorem cliqueNumH_le_delsartePlus {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) : (cliqueNumH M H : ℝ) ≤ delsartePlus M H := by
  obtain ⟨A, hA⟩ := (cayleyGraph M H).exists_isNClique_cliqueNum
  have hAne : A.Nonempty := Finset.card_pos.mp
    (hA.card_eq ▸ (SimpleGraph.cliqueNum_ne_zero_of_finite (cayleyGraph M H)).bot_lt)
  rw [cliqueNumH_def, ← hA.card_eq, ← sum_setAutoCorrAvg hAne]
  exact le_delsartePlus ⟨isStepFun_setAutoCorrAvg A, setAutoCorrAvg_zero hAne,
    setAutoCorrAvg_dftReal_nonneg A, fun z _ ↦ setAutoCorrAvg_nonneg A z, fun z hz ↦
      setAutoCorrAvg_eq_zero_of_notMem_divSetStar
        (hz <| divSetStar_subset_of_isClique h0 hH hA.isClique ·)⟩
/-- Weak Delsarte LP duality: $D^+(H)\,D^-(H') \le M$. -/
theorem delsartePlus_mul_delsarteMinus_le {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) :
    delsartePlus M H * delsarteMinus M (standardComplement M H) ≤ (M : ℝ) := by
  have hm := zero_lt_one.trans_le (one_le_delsarteMinus (zero_mem_standardComplement M H))
  rw [delsartePlus_def, ← le_div_iff₀ hm]
  refine csSup_le ⟨1, _, isDPlusAdmissible_singleton_zero h0, by simp⟩ fun _ ⟨h, hh, hs⟩ ↦ ?_
  subst hs; rw [le_div_iff₀ hm]
  rcases ((dftReal_zero_eq_sum h).symm ▸ hh.2.2.1 0).eq_or_lt with hs0 | hs_pos; · simp [← hs0]
  rw [delsarteMinus_def, mul_comm, ← le_div_iff₀ hs_pos]
  refine csSup_le ⟨1, _, isDMinus_of_isDPlus (isDPlusAdmissible_singleton_zero
    (zero_mem_standardComplement M H)), by simp⟩ fun _ ⟨g, hg, hs⟩ ↦ ?_
  subst hs; rw [le_div_iff₀ hs_pos, mul_comm]
  simpa [AddChar.realDftRe_apply_zero_char, hg.2.1, ZMod.card M] using
    ((AddChar.isDualDelsarteWitness_iff (standardComplement M H : Set (ZMod M)) h).mpr ⟨hh.2.1,
      fun _ hx ↦ hh.2.2.2.1 _ (not_not.mp (not_or.mp (mem_standardComplement_iff.not.mp hx)).2),
      fun x hx hne ↦ hh.2.2.2.2 x ((mem_standardComplement_iff.mp hx).resolve_left hne),
      fun _ ↦ realDftRe_eq_dftReal h _ ▸ hh.2.2.1 _⟩).realDftRe_zero_mul_le_mul_card_of_neg_mem
      ((AddChar.isDelsarteWitness_iff _ _).mpr ⟨fun _ ↦ hg.2.2.2 _, fun _ ↦
        realDftRe_eq_dftReal g _ ▸ hg.2.2.1 _⟩) fun _ hx ↦ by
      simpa using (unitMul_mem_iff (isStepClosed_standardComplement hH) (-1) _).mpr hx
/-- **Proposition `dual`**: for step-closed $H \subseteq \mathbb{Z}/M\mathbb{Z}$ with $0 \in H$,
$D^+(H)\,D^-(H') = M$. -/
theorem delsartePlus_mul_delsarteMinus_eq {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) :
    delsartePlus M H * delsarteMinus M (standardComplement M H) = (M : ℝ) := by
  refine le_antisymm (delsartePlus_mul_delsarteMinus_le h0 hH) ?_
  let H' := standardComplement M H; have hH' := isStepClosed_standardComplement hH
  have htot : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  let c : ZMod M → ℝ := fun _ ↦ 1; let RowIdx := Bool ⊕ (ZMod M ⊕ ZMod M)
  let Amat : Matrix RowIdx (ZMod M) ℝ := Matrix.of fun i z ↦ match i with
    | .inl true => if z = 0 then 1 else 0 | .inl false => if z = 0 then -1 else 0
    | .inr (.inl z₀) => if z₀ ∉ H' ∧ z = z₀ then 1 else 0
    | .inr (.inr ξ) => -(ZMod.stdAddChar (-(ξ * z)) : ℂ).re
  let bvec : RowIdx → ℝ := fun | .inl true => 1 | .inl false => -1 | .inr _ => 0
  have hfeas : ∃ x : ZMod M → ℝ, Amat *ᵥ x ≤ bvec := ⟨ZMod.setRealWeight {0}, fun i ↦ by
    rcases i with b | (z₀ | ξ)
    · cases b <;> simp [mulVec, dotProduct, Amat, bvec, ZMod.setRealWeight_apply]
    · rcases eq_or_ne 0 z₀ with rfl | hz₀ <;>
        simp [mulVec, dotProduct, Amat, bvec, ZMod.setRealWeight_apply, H', *]
    · simp [mulVec, dotProduct, Amat, bvec, ZMod.setRealWeight_apply]⟩
  have hbound : ∀ x, Amat *ᵥ x ≤ bvec → c ⬝ᵥ x ≤ delsarteMinus M H' := fun x hx ↦ by
    have hx0 : x 0 = 1 := by
      have h1 := hx (.inl true); have h2 := hx (.inl false)
      simp [mulVec, dotProduct, Amat, bvec] at h1 h2; linarith
    simpa [c, dotProduct, ← ZMod.sum_unitAverage M x] using le_delsarteMinus
      ⟨ZMod.isStepFun_unitAverage M x, by simp [ZMod.unitAverage_apply, hx0,
        ZMod.card_units_eq_totient, inv_mul_cancel₀ htot.ne'],
      fun ξ ↦ (dftReal_unitAverage x ξ).symm ▸ mul_nonneg (inv_nonneg.mpr htot.le)
        (Finset.sum_nonneg fun u _ ↦ by
          simpa [mulVec, dotProduct, Amat, bvec, ← dftReal_eq_sum_re,
            mul_comm ((u : ZMod M) * ξ) _] using hx (.inr (.inr ((u : ZMod M) * ξ)))),
      fun z hz ↦ (ZMod.unitAverage_apply M x z).symm ▸ mul_nonpos_of_nonneg_of_nonpos
        (inv_nonneg.mpr htot.le) (Finset.sum_nonpos fun u _ ↦ by
          have huz : (u : ZMod M) * z ∉ H' := fun hm ↦
            hz (Finset.mem_coe.mp ((unitMul_mem_iff hH' u z).mp (Finset.mem_coe.mpr hm)))
          simpa [mulVec, dotProduct, Amat, bvec, huz] using hx (.inr (.inl ((u : ZMod M) * z))))⟩
  obtain ⟨u, hu0, huA, hub⟩ := (Matrix.farkas_affine hfeas c (delsarteMinus M H')).mp hbound
  let α := u (.inl true) - u (.inl false)
  let β (z : ZMod M) := u (.inr (.inl z)); let γ (ξ : ZMod M) := u (.inr (.inr ξ))
  have hα_le : α ≤ delsarteMinus M H' := by simpa [dotProduct, bvec, RowIdx,
    Fintype.sum_sum_type, Fintype.sum_bool, sub_eq_add_neg, α] using hub
  have hdual (z : ZMod M) : 1 + ZMod.dftReal M γ z =
      (if z = 0 then α else 0) + if z ∉ H' then β z else 0 := by
    have hr := congrFun huA z
    simp only [mulVec, dotProduct, transpose_apply, of_apply, RowIdx, Fintype.sum_sum_type,
      Fintype.sum_bool, Amat, neg_mul, Finset.sum_neg_distrib, c] at hr
    rw [Finset.sum_eq_single z (fun _ _ hne ↦ by simp [hne.symm]) (by simp),
      ← dftReal_eq_sum_re] at hr
    by_cases hz0 : z = 0 <;> by_cases hzH' : z ∈ H' <;> simp [hz0, hzH', α, β, γ] at hr ⊢ <;>
      linarith
  let W := ZMod.unitAverage M γ; let h₀ := ZMod.dftReal M (ZMod.setRealWeight {0} + W)
  have hbase : ZMod.IsStepFun M (ZMod.setRealWeight {0} + W) := ZMod.mem_stepSubmodule_iff.mp <|
    (ZMod.stepSubmodule M).add_mem (ZMod.mem_stepSubmodule_iff.mpr isStepFun_singleton_zero)
      (ZMod.mem_stepSubmodule_iff.mpr (ZMod.isStepFun_unitAverage M γ))
  have hh₀_dft (ξ : ZMod M) : ZMod.dftReal M h₀ ξ = (M : ℝ) * (ZMod.setRealWeight {0} ξ + W ξ) :=
    congrFun (ZMod.dftReal_dftReal_of_isStepFun _ hbase) ξ
  have hh₀_eval (z : ZMod M) : h₀ z = (M.totient : ℝ)⁻¹ * ∑ u : (ZMod M)ˣ,
      ((if (u : ZMod M) * z = 0 then α else 0) +
        if (u : ZMod M) * z ∉ H' then β ((u : ZMod M) * z) else 0) := by
    simp_rw [← hdual, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one, mul_add, inv_mul_cancel₀ htot.ne']
    have hadd : ZMod.dftReal M (ZMod.setRealWeight {0} + W) z =
        ZMod.dftReal M (ZMod.setRealWeight {0}) z + ZMod.dftReal M W z := by
      simp only [dftReal_eq_sum_re, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    dsimp only [h₀]; rw [hadd, dftReal_setRealWeight_singleton_zero, dftReal_unitAverage]
  have h0_rhs : h₀ 0 = α := by
    have hz : (0 : ZMod M) ∈ H' := zero_mem_standardComplement M H
    simp [hh₀_eval 0, hz, ZMod.card_units_eq_totient, inv_mul_cancel_left₀ htot.ne']
  have hW_nn (z : ZMod M) : 0 ≤ ZMod.unitAverage M γ z := ZMod.unitAverage_apply M γ z ▸
    mul_nonneg (inv_nonneg.mpr htot.le) (Finset.sum_nonneg fun u _ ↦ hu0 _)
  have hα_pos : 0 < α := by
    have h0e : h₀ 0 = 1 + ∑ z, W z :=
      (dftReal_zero_eq_sum _).trans (by simp [Finset.sum_add_distrib])
    linarith [Finset.sum_nonneg (s := Finset.univ) fun z _ ↦ hW_nn z]
  have hh_adm : IsDPlusAdmissible M H (α⁻¹ • h₀) := ⟨(ZMod.isStepFun_dftReal _ hbase).comp _,
    by simp [h0_rhs, hα_pos.ne'], fun ξ ↦ by
      rw [dftReal_smul, hh₀_dft]; exact mul_nonneg (inv_nonneg.mpr hα_pos.le)
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (setRealWeight_nonneg {0} ξ) (hW_nn ξ))),
    fun z _ ↦ mul_nonneg (inv_nonneg.mpr hα_pos.le) <| by
      rw [hh₀_eval]; exact mul_nonneg (inv_nonneg.mpr htot.le) (Finset.sum_nonneg fun u _ ↦
        add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> [exact le_rfl; exact hu0 _])),
    fun z hzH ↦ by
      have hH'z : ∀ u : (ZMod M)ˣ, (u : ZMod M) * z ∈ H' := fun u ↦
        (unitMul_mem_iff hH' u z).mpr (mem_standardComplement_iff.mpr (Or.inr hzH))
      simp [Pi.smul_apply, hh₀_eval, Units.mul_right_eq_zero,
        show z ≠ 0 from (hzH <| · ▸ h0), hH'z]⟩
  have h1 : (M : ℝ) ≤ ∑ z : ZMod M, h₀ z := by
    rw [← dftReal_zero_eq_sum, hh₀_dft, ZMod.setRealWeight_apply, ite_eq_left_iff.mpr (by simp)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hW_nn 0])
  nlinarith [le_delsartePlus hh_adm, one_le_delsartePlus h0, show α * ∑ z, (α⁻¹ • h₀) z =
    ∑ z, h₀ z by simp [Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hα_pos.ne']]
end
end DelsarteLP

/-! ### Section 2.4: Divisor-Class and Fourier-Support Consequences -/

section TilingConsequences
/-- Prime powers $p^\alpha \mid M$ such that $R_{M/p^\alpha} \subseteq H$. -/
noncomputable def stepPrimePowDivisors (M : ℕ) (H : Finset (ZMod M)) : Finset ℕ :=
  @Finset.filter ℕ (fun s ↦ IsPrimePow s ∧ ((M / s : ℕ) : ZMod M) ∈ H)
    (Classical.decPred _) M.divisors
/-- Definitional formula for `stepPrimePowDivisors`. -/
theorem stepPrimePowDivisors_def (M : ℕ) (H : Finset (ZMod M)) :
    stepPrimePowDivisors M H = @Finset.filter ℕ
      (fun s ↦ IsPrimePow s ∧ ((M / s : ℕ) : ZMod M) ∈ H) (Classical.decPred _) M.divisors := by
  rfl
/-- Membership characterization for `stepPrimePowDivisors`. -/
@[simp, grind =] theorem mem_stepPrimePowDivisors_iff {M : ℕ} [NeZero M] {H : Finset (ZMod M)}
    {s : ℕ} :
    s ∈ stepPrimePowDivisors M H ↔ s ∣ M ∧ IsPrimePow s ∧ ((M / s : ℕ) : ZMod M) ∈ H := by
  simp [stepPrimePowDivisors_def, Nat.mem_divisors, NeZero.ne M]
/-- Cyclotomic prime-power weight $k_H := \prod_{p^\alpha \in S_H} \Phi_{p^\alpha}(1)$. -/
noncomputable def stepPrimePowWeight (M : ℕ) (H : Finset (ZMod M)) : ℝ :=
  ∏ s ∈ stepPrimePowDivisors M H, (Polynomial.cyclotomic s ℝ).eval 1
/-- Definitional formula for `stepPrimePowWeight`. -/
theorem stepPrimePowWeight_def (M : ℕ) (H : Finset (ZMod M)) :
    stepPrimePowWeight M H =
      ∏ s ∈ stepPrimePowDivisors M H, (Polynomial.cyclotomic s ℝ).eval 1 := by rfl
/-- Product-of-base-primes form $k_H = \prod_{s \in S_H} s.\mathrm{minFac}$. -/
theorem stepPrimePowWeight_eq_prod_minFac (M : ℕ) (H : Finset (ZMod M)) :
    stepPrimePowWeight M H = ∏ s ∈ stepPrimePowDivisors M H, (s.minFac : ℝ) := by
  rw [stepPrimePowWeight_def]
  exact Finset.prod_congr rfl fun _ hs ↦ eval_one_cyclotomic_real_of_isPrimePow
    ((@Finset.mem_filter ℕ (fun s ↦ IsPrimePow s ∧ ((M / s : ℕ) : ZMod M) ∈ H)
      (Classical.decPred _) M.divisors _).mp ((stepPrimePowDivisors_def M H).symm ▸ hs)).2.1
private lemma div_natCast_ne_zero_of_isPrimePow {M : ℕ} [NeZero M] {s : ℕ} (hsM : s ∣ M)
    (hs : IsPrimePow s) : ((M / s : ℕ) : ZMod M) ≠ 0 := fun h0 ↦
  (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hsM) hs.pos).ne' <| by
    simpa [ZMod.val_natCast_of_lt (Nat.div_lt_self (NeZero.pos M) hs.one_lt)] using
      congrArg ZMod.val h0
/-- **Identity `kh`**: $k_H\,k_{H'} = M$. -/
theorem stepPrimePowWeight_mul_standardComplement (M : ℕ) [NeZero M] (H : Finset (ZMod M)) :
    stepPrimePowWeight M H * stepPrimePowWeight M (standardComplement M H) = (M : ℝ) := by
  have hdisj : Disjoint (stepPrimePowDivisors M H)
      (stepPrimePowDivisors M (standardComplement M H)) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    ((mem_standardComplement_iff.mp (mem_stepPrimePowDivisors_iff.mp h2).2.2).resolve_left
      (div_natCast_ne_zero_of_isPrimePow (mem_stepPrimePowDivisors_iff.mp h1).1
        (mem_stepPrimePowDivisors_iff.mp h1).2.1)) (mem_stepPrimePowDivisors_iff.mp h1).2.2
  have hunion : stepPrimePowDivisors M H ∪ stepPrimePowDivisors M (standardComplement M H) =
      M.divisors.filter IsPrimePow := by
    ext s; simp only [Finset.mem_union, mem_stepPrimePowDivisors_iff, Finset.mem_filter,
      Nat.mem_divisors, mem_standardComplement_iff]; have := NeZero.ne M; tauto
  have htile : ZMod.IsTiling ({0} : Finset (ZMod M)) Finset.univ :=
    ZMod.isTiling_iff_existsUnique.mpr fun x ↦
      ⟨(0, x), by simp, fun ⟨a, b⟩ hab ↦ by rcases by simpa using hab with ⟨rfl, rfl⟩; simp⟩
  have ht0 := ZMod.satisfiesT1_iff_nat.mp htile.satisfiesT1_left
  have hS0 : ZMod.primePowCyclotomicDivisors ({0} : Finset (ZMod M)) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun s hs ↦ (Nat.minFac_prime
      (ZMod.mem_primePowCyclotomicDivisors_iff.mp hs).2.1.ne_one).ne_one <| Nat.dvd_one.mp <|
      (Finset.card_singleton _ ▸ ht0.symm) ▸ Finset.dvd_prod_of_mem (fun t : ℕ ↦ t.minFac) hs
  rw [stepPrimePowWeight_eq_prod_minFac, stepPrimePowWeight_eq_prod_minFac,
    ← Finset.prod_union hdisj, hunion, ← htile.union_primePowCyclotomicDivisors, hS0,
    Finset.empty_union]; exact_mod_cast (by
    simpa [ZMod.card] using (ZMod.satisfiesT1_iff_nat.mp htile.satisfiesT1_right).symm)
section
variable {M : ℕ} [NeZero M]
private lemma lp_sandwich_eq {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmul : a * b = (M : ℝ)) (hle1 : a ≤ delsartePlus M H)
    (hle2 : b ≤ delsartePlus M (standardComplement M H)) : delsartePlus M H = a ∧
      delsarteMinus M H = a ∧ delsartePlus M (standardComplement M H) = b ∧
      delsarteMinus M (standardComplement M H) = b := by
  have hd2 := delsartePlus_mul_delsarteMinus_eq (zero_mem_standardComplement M H)
    (isStepClosed_standardComplement hH)
  rw [standardComplement_standardComplement h0, mul_comm] at hd2
  have hm_le : delsarteMinus M H ≤ a := le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hle2
    (zero_le_one.trans (one_le_delsarteMinus h0))).trans_eq (hd2.trans hmul.symm)) hb
  have hm := le_antisymm hm_le (hle1.trans (delsartePlus_le_delsarteMinus H))
  have hp := le_antisymm ((delsartePlus_le_delsarteMinus H).trans hm_le) hle1
  exact ⟨hp, hm, mul_left_cancel₀ ha.ne' ((hm ▸ hd2).trans hmul.symm), mul_left_cancel₀ ha.ne'
    ((hp ▸ delsartePlus_mul_delsarteMinus_eq h0 hH).trans hmul.symm)⟩
/-- **Proposition `divh`**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with
$Div^\ast(A) \subseteq H$ and $Div^\ast(B) \subseteq H'$, then $|A| = \omega(H) = D^+(H) = D^-(H)$
and $|B| = \omega(H') = D^+(H') = D^-(H')$. -/
theorem delsarte_eq_of_isTiling_divSetStar_subset {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) {A B : Finset (ZMod M)}
    (hAB : ZMod.IsTiling A B) (hAH : divSetStar M A ⊆ H)
    (hBH' : divSetStar M B ⊆ standardComplement M H) :
    ((A.card : ℝ) = (cliqueNumH M H : ℝ) ∧
      (cliqueNumH M H : ℝ) = delsartePlus M H ∧ delsartePlus M H = delsarteMinus M H) ∧
    ((B.card : ℝ) = (cliqueNumH M (standardComplement M H) : ℝ) ∧
      (cliqueNumH M (standardComplement M H) : ℝ) = delsartePlus M (standardComplement M H) ∧
      delsartePlus M (standardComplement M H) = delsarteMinus M (standardComplement M H)) := by
  have hAw : (A.card : ℝ) ≤ cliqueNumH M H :=
    Nat.cast_le.mpr (isClique_of_divSetStar_subset hH hAH).card_le_cliqueNum
  have hBw : (B.card : ℝ) ≤ cliqueNumH M (standardComplement M H) := Nat.cast_le.mpr
    (isClique_of_divSetStar_subset (isStepClosed_standardComplement hH) hBH').card_le_cliqueNum
  have hw := cliqueNumH_le_delsartePlus h0 hH; have hw' := cliqueNumH_le_delsartePlus
    (zero_mem_standardComplement M H) (isStepClosed_standardComplement hH)
  obtain ⟨hp, hm, hp', hm'⟩ := lp_sandwich_eq h0 hH
    (Nat.cast_pos.mpr hAB.nonempty_left.card_pos) (Nat.cast_pos.mpr hAB.nonempty_right.card_pos)
    (by exact_mod_cast hAB.card_mul_card) (hAw.trans hw) (hBw.trans hw')
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩
/-- **Proposition `divh2`**: if $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with $Div^\ast(A) = H$,
then $|A| = \omega(H) = D^{\delta_M+}(H) = D^+(H) = D^-(H)$ and
$|B| = \omega(H') = D^+(H') = D^-(H')$. -/
theorem delsarteDeltaPlus_eq_of_isTiling_divSetStar_eq {H : Finset (ZMod M)}
    (h0 : (0 : ZMod M) ∈ H) (hH : ZMod.IsStepClosed M (H : Set (ZMod M)))
    {A B : Finset (ZMod M)} (hAB : ZMod.IsTiling A B) (hAH : divSetStar M A = H) :
    ((A.card : ℝ) = (cliqueNumH M H : ℝ) ∧
      (cliqueNumH M H : ℝ) = delsarteDeltaPlus M H (deltaLowerBound M) ∧
      delsarteDeltaPlus M H (deltaLowerBound M) = delsartePlus M H ∧
      delsartePlus M H = delsarteMinus M H) ∧
    ((B.card : ℝ) = (cliqueNumH M (standardComplement M H) : ℝ) ∧
      (cliqueNumH M (standardComplement M H) : ℝ) = delsartePlus M (standardComplement M H) ∧
      delsartePlus M (standardComplement M H) = delsarteMinus M (standardComplement M H)) := by
  have hBH' : divSetStar M B ⊆ standardComplement M H := fun _ hzB ↦
    mem_standardComplement_iff.mpr <| or_iff_not_imp_left.mpr fun hz0 hzH ↦ hz0 <|
      Finset.mem_singleton.mp <| ((sands_tiling_iff A B).mp hAB).2 ▸
        Finset.mem_inter.mpr ⟨hAH.symm ▸ hzH, hzB⟩
  have hdiv := delsarte_eq_of_isTiling_divSetStar_subset h0 hH hAB hAH.subset hBH'
  have hAne := hAB.nonempty_left
  have hA_le : (A.card : ℝ) ≤ delsarteDeltaPlus M H (deltaLowerBound M) :=
    (delsarteDeltaPlus_def M H _).symm ▸ le_csSup (bddAbove_delsarteDeltaPlus M H _) ⟨_,
      ⟨isStepFun_setAutoCorrAvg A, setAutoCorrAvg_zero hAne, setAutoCorrAvg_dftReal_nonneg A,
      fun z hzH ↦ by
        obtain ⟨a₁, ha₁, a₂, ha₂, hgcd⟩ :=
          ZMod.mem_divSet_iff.mp (mem_divSetStar_iff.mp (hAH.symm ▸ hzH))
        have htot := Nat.totient_pos.mpr (NeZero.pos M); have hAc := hAne.card_pos
        have hg := setAutoCorrAvg_ge_deltaLowerBound (ne_of_gt <| by
          rw [ZMod.isStepFun_iff.mp (isStepFun_setAutoCorrAvg A) hgcd.symm,
            setAutoCorrAvg_apply, ZMod.unitAverage_apply]
          refine mul_pos (by positivity) (Finset.sum_pos'
            (fun _ _ ↦ setAutoCorrUnavg_nonneg A _) ⟨1, Finset.mem_univ _, ?_⟩)
          rw [Units.val_one, one_mul, setAutoCorrUnavg_apply, ZMod.realConv_apply]
          exact mul_pos (by positivity) (Finset.sum_pos' (fun _ _ ↦ mul_nonneg
            (setRealWeight_nonneg _ _) (setRealWeight_nonneg _ _)) ⟨a₁, Finset.mem_univ _,
              by simp [ZMod.setRealWeight_apply, ha₁, ha₂]⟩))
        exact hg.1.trans hg.2,
      fun z hz ↦ setAutoCorrAvg_eq_zero_of_notMem_divSetStar (hAH ▸ hz)⟩, sum_setAutoCorrAvg hAne⟩
  have hd_le := delsarteDeltaPlus_le_delsartePlus (deltaLowerBound_pos M) (H := H)
  exact ⟨⟨hdiv.1.1, by linarith, by linarith, hdiv.1.2.2⟩, hdiv.2⟩
private lemma dftReal_setAutoCorrAvg_eq_zero_of_dft_eq_zero (C : Finset (ZMod M)) {z : ZMod M}
    (hz : ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight C) z = 0) :
    ZMod.dftReal M (setAutoCorrAvg M C) z = 0 := by
  rw [ZMod.dftReal_apply, dft_setAutoCorrAvg, Complex.ofReal_re, Finset.sum_eq_zero fun r hr ↦ ?_,
    mul_zero]
  obtain ⟨u, rfl⟩ := show IsUnit r by
    rw [← ZMod.natCast_zmod_val r, ZMod.isUnit_iff_coprime]; exact ZMod.mem_gcdStratum_iff.mp hr
  rw [(unitMul_mem_iff (ZMod.isStepClosed_zeroSet_dft_setRealWeight C) u z).mpr hz, norm_zero,
    sq, mul_zero]
private lemma scale_dftReal_setAutoCorrAvg_props {A B : Finset (ZMod M)}
    (hAB : ZMod.IsTiling A B) :
    let u := (A.card : ℝ)⁻¹ • ZMod.dftReal M (setAutoCorrAvg M A)
    ZMod.IsStepFun M u ∧ u 0 = 1 ∧ (∀ ξ, 0 ≤ ZMod.dftReal M u ξ) ∧
      (∀ z, 0 ≤ u z) ∧ ∑ z : ZMod M, u z = (B.card : ℝ) := by
  have hAne := hAB.nonempty_left; have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
  refine ⟨(ZMod.isStepFun_dftReal _ (isStepFun_setAutoCorrAvg A)).comp _, by
    rw [Pi.smul_apply, smul_eq_mul, dftReal_zero_eq_sum, sum_setAutoCorrAvg hAne,
      inv_mul_cancel₀ hApos.ne'], fun ξ ↦ by
      rw [dftReal_smul,
        congrFun (ZMod.dftReal_dftReal_of_isStepFun _ (isStepFun_setAutoCorrAvg A)) ξ]
      exact mul_nonneg (inv_nonneg.mpr hApos.le)
        (mul_nonneg (Nat.cast_nonneg _) (setAutoCorrAvg_nonneg A ξ)),
    fun z ↦ mul_nonneg (inv_nonneg.mpr hApos.le) (setAutoCorrAvg_dftReal_nonneg A z), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_dftReal_eq_mul_zero
    (isStepFun_setAutoCorrAvg A), setAutoCorrAvg_zero hAne, mul_one]
  exact (inv_mul_eq_iff_eq_mul₀ hApos.ne').mpr (by exact_mod_cast hAB.card_mul_card.symm)
/-- **Proposition `hat1`**: for $\delta = (M^2\phi(M))^{-1}$, if
$A \oplus B = \mathbb{Z}/M\mathbb{Z}$ and $H = \mathrm{supp}|\hat{\mathbf{1}}_A|^2$ with
$0 \in H$ step-closed, then $D^{\delta+}(H) = D^+(H) = D^-(H) = k_H = |B|$ and
$D^+(H') = D^-(H') = k_{H'} = |A|$. -/
theorem delsarte_eq_of_isTiling_dft_support {H : Finset (ZMod M)} (h0 : (0 : ZMod M) ∈ H)
    (hH : ZMod.IsStepClosed M (H : Set (ZMod M))) {A B : Finset (ZMod M)}
    (hAB : ZMod.IsTiling A B) (hsupp : (H : Set (ZMod M)) =
      Function.support (ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A))) :
    let δ : ℝ := ((M : ℝ) ^ 2 * (M.totient : ℝ))⁻¹
    (delsarteDeltaPlus M H δ = delsartePlus M H ∧ delsartePlus M H = delsarteMinus M H ∧
      delsarteMinus M H = stepPrimePowWeight M H ∧ stepPrimePowWeight M H = (B.card : ℝ)) ∧
    (delsartePlus M (standardComplement M H) = delsarteMinus M (standardComplement M H) ∧
      delsarteMinus M (standardComplement M H) = stepPrimePowWeight M (standardComplement M H) ∧
      stepPrimePowWeight M (standardComplement M H) = (A.card : ℝ)) := by
  intro δ; have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAB.nonempty_left.card_pos
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hAB.nonempty_right.card_pos
  have htot : (0 : ℝ) < M.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))
  have hcard : (A.card : ℝ) * B.card = M := by exact_mod_cast hAB.card_mul_card
  have hAM : (A.card : ℝ) ≤ M := Nat.cast_le.mpr ((Finset.card_le_univ A).trans_eq (ZMod.card M))
  have hHsupp (z : ZMod M) : z ∈ H ↔ ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) z ≠ 0 :=
    Finset.mem_coe.symm.trans (hsupp ▸ Iff.rfl)
  have hS_eq : ZMod.primePowCyclotomicDivisors A =
      stepPrimePowDivisors M (standardComplement M H) := by
    ext s; simp only [ZMod.mem_primePowCyclotomicDivisors_iff, mem_stepPrimePowDivisors_iff,
      mem_standardComplement_iff]
    refine and_congr_right fun hsM ↦ and_congr_right fun hs ↦ ?_
    have hq : M / s ∈ M.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hsM, NeZero.ne M⟩
    rw [cyclotomic_dvd_setMaskPoly_iff_dft_zero hsM hs.ne_zero A]
    exact ⟨fun hz ↦ Or.inr fun hH ↦ (hHsupp _).mp hH (hz _
      (ZMod.mem_gcdStratum_iff.mpr (gcd_natCast_divisor_val hq))), fun hm ξ hξ ↦
      ZMod.isStepClosed_iff.mp (ZMod.isStepClosed_zeroSet_dft_setRealWeight A)
        ((gcd_natCast_divisor_val hq).trans (ZMod.mem_gcdStratum_iff.mp hξ).symm)
        (by_contra fun hnz ↦ hm.resolve_left (div_natCast_ne_zero_of_isPrimePow hsM hs)
          ((hHsupp _).mpr hnz))⟩
  have hkH' : stepPrimePowWeight M (standardComplement M H) = (A.card : ℝ) := by
    rw [stepPrimePowWeight_eq_prod_minFac, ← hS_eq]
    exact_mod_cast (ZMod.satisfiesT1_iff_nat.mp hAB.satisfiesT1_left).symm
  have hkH : stepPrimePowWeight M H = (B.card : ℝ) := mul_right_cancel₀ hApos.ne'
    ((hkH' ▸ stepPrimePowWeight_mul_standardComplement M H).trans (by rw [← hcard, mul_comm]))
  obtain ⟨hu_st, hu0, hu_dft, _, hu_sum⟩ := scale_dftReal_setAutoCorrAvg_props hAB
  have hB_le : (B.card : ℝ) ≤ delsarteDeltaPlus M H δ := (delsarteDeltaPlus_def M H δ).symm ▸
    le_csSup (bddAbove_delsarteDeltaPlus M H δ) ⟨_, ⟨hu_st, hu0, hu_dft, fun z hzH ↦ by
      have hne0 : ZMod.dft (Complex.ofReal ∘ setAutoCorrAvg M A) z ≠ 0 := by
        rw [dft_setAutoCorrAvg, Complex.ofReal_ne_zero]
        refine mul_ne_zero (inv_ne_zero (mul_pos hApos htot).ne') (Finset.sum_pos'
          (fun _ _ ↦ sq_nonneg _) ⟨1, ZMod.mem_gcdStratum_iff.mpr (by
            rcases eq_or_ne M 1 with rfl | hM <;> simp [ZMod.val_one'', *]), by
            rw [one_mul, sq_pos_iff, norm_ne_zero_iff]; exact (hHsupp z).mp hzH⟩).ne'
      have hinv : δ ≤ (A.card : ℝ)⁻¹ * ((A.card : ℝ) * M.totient)⁻¹ := by
        dsimp only [δ]; rw [← mul_inv, ← mul_assoc, ← sq]; gcongr
      exact hinv.trans <| mul_le_mul_of_nonneg_left
        (ZMod.dftReal_apply M (setAutoCorrAvg M A) z ▸
          (dft_setAutoCorrAvg_ge_deltaLowerBound hne0).2.2) (inv_nonneg.mpr hApos.le),
      fun z hzH ↦ by
        rw [Pi.smul_apply, smul_eq_mul, dftReal_setAutoCorrAvg_eq_zero_of_dft_eq_zero A
          (by_contra fun hnz ↦ hzH ((hHsupp z).mpr hnz)), mul_zero]⟩, hu_sum⟩
  obtain ⟨hv_st, hv0, hv_dft, hv_nn, hv_sum⟩ := scale_dftReal_setAutoCorrAvg_props hAB.symm
  have htfae := (isTiling_tfae_poly_cyclotomic_fourier A B).out 1 4
  have hdd := delsarteDeltaPlus_le_delsartePlus (H := H)
    (inv_pos.mpr <| mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos M))) htot)
  obtain ⟨hp, hm, hp', hm'⟩ := lp_sandwich_eq h0 hH hBpos hApos (mul_comm (A.card : ℝ)
    (B.card : ℝ) ▸ hcard) (hB_le.trans hdd) (hv_sum ▸ le_delsartePlus ⟨hv_st, hv0, hv_dft,
      fun z _ ↦ hv_nn z, fun z hzH' ↦ by
      rw [mem_standardComplement_iff, not_or, not_not] at hzH'
      rw [Pi.smul_apply, smul_eq_mul, dftReal_setAutoCorrAvg_eq_zero_of_dft_eq_zero B
        ((htfae.mp hAB).2 z hzH'.1 |>.resolve_left ((hHsupp z).mp hzH'.2)), mul_zero]⟩)
  exact ⟨⟨by linarith, by linarith, by rw [hm, hkH], hkH⟩,
    ⟨by linarith, by rw [hm', hkH'], hkH'⟩⟩
end
end TilingConsequences

end Papers.arxiv_2411_03854
