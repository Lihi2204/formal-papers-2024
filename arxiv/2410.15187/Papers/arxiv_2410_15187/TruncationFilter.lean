module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v2), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.CrossOrderExpansion

/-!
# Pure-Filter Block DFT Sum Bounds and Product-Mean Cumulant Expansion (`arXiv:2410.15187v2`)

Implements the pure-filter block DFT sum bounds and mixed-process product-mean cumulant expansion
used to control the truncation variance in Section 4 (`\label{thm:lin-test}`) under standard Lean
axioms:
* `filterBlockConv`, `filterBlockAbsConv`, `filterDFTBlockSumFin`, `filterBlockNorm`;
* `norm_filterDFTBlockSumFin_le`: uniform `O(T)` resonant and `O(1)` non-resonant block DFT bound
  depending solely on `ψ` (`filterBlockNorm ψ m`);
* `complexJointCumulant_finset_sampleDFT_twoSidedLinearProcess_comp`: exact factorization into
  innovation block cumulant times `filterDFTBlockSumFin`;
* `prodMeanEst` and `mul_complexJointCumulant_prodMeanEst_eq_sum`: mixed-process 2-row
  Leonov-Shiryaev expansion for `prodMeanEst`.
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex ComplexConjugate Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

section FilterBlockBound

private lemma summable_pi_norm_prod' {R : Type*} [NormedCommRing R] [CompleteSpace R] :
    ∀ {k : ℕ} (g : Fin k → ℤ → R), (∀ i : Fin k, Summable fun j : ℤ ↦ ‖g i j‖) →
      (Summable fun x : Fin k → ℤ ↦ ‖∏ i : Fin k, g i (x i)‖) ∧
        (∑' x : Fin k → ℤ, ∏ i : Fin k, g i (x i)) = ∏ i : Fin k, ∑' j : ℤ, g i j
  | 0, _, _ => ⟨summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦
      absurd (Finset.mem_univ x) hx,
      by rw [tsum_fintype, Finset.univ_unique, sum_singleton]; simp⟩
  | k + 1, g, hg => by
    obtain ⟨ih_s, ih_eq⟩ := summable_pi_norm_prod' (fun i : Fin k ↦ g i.succ) (fun i ↦ hg i.succ)
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) :=
      ⟨fun x ↦ (x 0, fun i ↦ x i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j, fun _ ↦ rfl⟩
    refine ⟨e.symm.summable_iff.mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ by
          dsimp only [Function.comp_apply, e]
          rw [Fin.prod_univ_succ]; exact norm_mul_le _ _)
        ((hg 0).mul_of_nonneg ih_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))), ?_⟩
    rw [← e.symm.tsum_eq,
      show (fun p : ℤ × (Fin k → ℤ) ↦ ∏ i : Fin (k + 1), g i (e.symm p i)) =
        fun p ↦ g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i) from funext fun _ ↦ by
        rw [Fin.prod_univ_succ]; rfl,
      ← tsum_mul_tsum_of_summable_norm (hg 0) ih_s, ih_eq, Fin.prod_univ_succ]

private def lagProdEquiv' (k : ℕ) : ℤ × (Fin k → ℤ) ≃ ℤ × (Fin k → ℤ) where
  toFun p := (p.1, fun i : Fin k ↦ p.1 + p.2 i)
  invFun q := (q.1, fun i : Fin k ↦ q.2 i - q.1)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

private lemma summable_lag_prod' {k : ℕ} {g₀ : ℤ → ℝ} {g : Fin k → ℤ → ℝ}
    (hg₀_nn : ∀ u : ℤ, 0 ≤ g₀ u) (hg_nn : ∀ (i : Fin k) (j : ℤ), 0 ≤ g i j)
    (hg₀ : Summable g₀) (hg : ∀ i : Fin k, Summable (g i)) :
    (Summable fun p : ℤ × (Fin k → ℤ) ↦ g₀ p.1 * ∏ i : Fin k, g i (p.1 + p.2 i)) ∧
      (∑' p : ℤ × (Fin k → ℤ), g₀ p.1 * ∏ i : Fin k, g i (p.1 + p.2 i)) =
        (∑' u : ℤ, g₀ u) * ∏ i : Fin k, ∑' j : ℤ, g i j := by
  obtain ⟨hpi_s, hpi_eq⟩ := summable_pi_norm_prod' (R := ℝ) g fun i ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nn i _)] using hg i
  have hg₀n : Summable fun u : ℤ ↦ ‖g₀ u‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg₀_nn _)] using hg₀
  refine ⟨(lagProdEquiv' k).symm.summable_iff.mp ?_, ?_⟩
  · convert hg₀n.mul_of_nonneg hpi_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) using 1
    ext p; dsimp only [Function.comp_apply, lagProdEquiv']
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀_nn p.1), Real.norm_eq_abs,
      abs_of_nonneg (prod_nonneg fun i _ ↦ hg_nn i _)]; simp
  · have hrew := (lagProdEquiv' k).tsum_eq (fun p ↦ g₀ p.1 * ∏ i : Fin k, g i (p.2 i))
    dsimp only [lagProdEquiv', Equiv.coe_fn_mk] at hrew
    rw [hrew, ← tsum_mul_tsum_of_summable_norm hg₀n hpi_s, hpi_eq]

private lemma summable_tsum_snd' {α β : Type*} {f : α × β → ℝ} (hf : Summable f) :
    (Summable fun b : β ↦ ∑' a : α, f (a, b)) ∧
      (∑' b : β, ∑' a : α, f (a, b)) = ∑' p : α × β, f p :=
  have hfib := hf.prod_symm.hasSum.prod_fiberwise fun b : β ↦
    (hf.comp_injective (Prod.mk_left_injective b)).hasSum
  ⟨hfib.summable, hfib.tsum_eq.trans ((Equiv.prodComm β α).tsum_eq f)⟩

/-- Pure-filter lag convolution `∑' u, ψ u * ∏ i, ψ (u + h i)`. -/
noncomputable def filterBlockConv {m : ℕ} (ψ : ℤ → ℝ) (h : Fin m → ℤ) : ℝ :=
  ∑' u : ℤ, ψ u * ∏ i : Fin m, ψ (u + h i)

theorem filterBlockConv_def {m : ℕ} (ψ : ℤ → ℝ) (h : Fin m → ℤ) :
    filterBlockConv ψ h = ∑' u : ℤ, ψ u * ∏ i : Fin m, ψ (u + h i) := rfl

/-- Pure-filter absolute lag convolution `∑' u, |ψ u| * ∏ i, |ψ (u + h i)|`. -/
noncomputable def filterBlockAbsConv {m : ℕ} (ψ : ℤ → ℝ) (h : Fin m → ℤ) : ℝ :=
  ∑' u : ℤ, |ψ u| * ∏ i : Fin m, |ψ (u + h i)|

theorem filterBlockAbsConv_def {m : ℕ} (ψ : ℤ → ℝ) (h : Fin m → ℤ) :
    filterBlockAbsConv ψ h = ∑' u : ℤ, |ψ u| * ∏ i : Fin m, |ψ (u + h i)| := rfl

private lemma summable_lag_abs' {m : ℕ} {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|) :
    (Summable fun p : ℤ × (Fin m → ℤ) ↦ |ψ p.1| * ∏ i : Fin m, |ψ (p.1 + p.2 i)|) ∧
      (∑' p : ℤ × (Fin m → ℤ), |ψ p.1| * ∏ i : Fin m, |ψ (p.1 + p.2 i)|) =
        (∑' j : ℤ, |ψ j|) ^ (m + 1) := by
  obtain ⟨hs, heq⟩ := summable_lag_prod' (g₀ := fun u ↦ |ψ u|) (g := fun _ u ↦ |ψ u|)
    (fun _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) hψ (fun _ : Fin m ↦ hψ)
  exact ⟨hs, by simpa only [prod_const, card_univ, Fintype.card_fin, pow_succ'] using heq⟩

private lemma abs_filterBlockConv_le {m : ℕ} {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|)
    (h : Fin m → ℤ) : |filterBlockConv ψ h| ≤ filterBlockAbsConv ψ h := by
  have hinner : Summable fun u : ℤ ↦ |ψ u| * ∏ i : Fin m, |ψ (u + h i)| :=
    ((summable_lag_abs' hψ).1.comp_injective (Prod.mk_left_injective h)).congr fun _ ↦ rfl
  rw [filterBlockConv, filterBlockAbsConv, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hinner)).trans_eq
    (tsum_congr fun _ ↦ by simp [Real.norm_eq_abs])

private lemma filterBlockAbsConv_nonneg {m : ℕ} (ψ : ℤ → ℝ) (h : Fin m → ℤ) :
    0 ≤ filterBlockAbsConv ψ h :=
  tsum_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ ↦ abs_nonneg _)

private lemma tsum_filterBlockAbsConv {m : ℕ} {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|) :
    Summable (filterBlockAbsConv (m := m) ψ) ∧
      ∑' h : Fin m → ℤ, filterBlockAbsConv ψ h = (∑' j : ℤ, |ψ j|) ^ (m + 1) := by
  obtain ⟨hs, heq⟩ := summable_lag_abs' (m := m) hψ
  obtain ⟨hfib, hfeq⟩ := summable_tsum_snd' hs
  exact ⟨hfib, hfeq.trans heq⟩

private lemma tsum_sum_abs_mul_filterBlockAbsConv_le {m : ℕ} {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|) :
    (Summable fun h : Fin m → ℤ ↦ (∑ i : Fin m, |(h i : ℝ)|) * filterBlockAbsConv ψ h) ∧
      ∑' h : Fin m → ℤ, (∑ i : Fin m, |(h i : ℝ)|) * filterBlockAbsConv ψ h ≤
        2 * (m : ℝ) * (∑' j : ℤ, |ψ j|) ^ m * (∑' j : ℤ, |(j : ℝ)| * |ψ j|) := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  have hcoord (m₀ : Fin m) :
      (Summable fun h : Fin m → ℤ ↦ |(h m₀ : ℝ)| * filterBlockAbsConv ψ h) ∧
        ∑' h : Fin m → ℤ, |(h m₀ : ℝ)| * filterBlockAbsConv ψ h ≤
          2 * (∑' j : ℤ, |ψ j|) ^ m * (∑' j : ℤ, |(j : ℝ)| * |ψ j|) := by
    let g (i : Fin m) (j : ℤ) : ℝ := if i = m₀ then |(j : ℝ)| * |ψ j| else |ψ j|
    obtain ⟨hlag1, heq1⟩ := summable_lag_prod' (g₀ := fun u ↦ |ψ u|) (g := g)
      (fun _ ↦ abs_nonneg _) (fun _ _ ↦ by dsimp [g]; split_ifs <;> positivity) hψ
      (fun _ ↦ by dsimp [g]; split_ifs; exacts [hψ1, hψ])
    obtain ⟨hlag2, heq2⟩ := summable_lag_prod' (g₀ := fun u ↦ |(u : ℝ)| * |ψ u|)
      (g := fun _ u ↦ |ψ u|) (fun _ ↦ by positivity) (fun _ _ ↦ abs_nonneg _) hψ1 (fun _ ↦ hψ)
    obtain ⟨hfib1_s, hfib1_eq⟩ := summable_tsum_snd' hlag1
    obtain ⟨hfib2_s, hfib2_eq⟩ := summable_tsum_snd' hlag2
    have hpt (h : Fin m → ℤ) : |(h m₀ : ℝ)| * filterBlockAbsConv ψ h ≤
        (∑' u : ℤ, |ψ u| * ∏ i, g i (u + h i)) +
          ∑' u : ℤ, (|(u : ℝ)| * |ψ u|) * ∏ i : Fin m, |ψ (u + h i)| := by
      have hin1 : Summable fun u : ℤ ↦ |ψ u| * ∏ i : Fin m, g i (u + h i) :=
        (hlag1.comp_injective (Prod.mk_left_injective h)).congr fun _ ↦ rfl
      have hin2 : Summable fun u : ℤ ↦ (|(u : ℝ)| * |ψ u|) * ∏ i : Fin m, |ψ (u + h i)| :=
        (hlag2.comp_injective (Prod.mk_left_injective h)).congr fun _ ↦ rfl
      rw [filterBlockAbsConv, ← tsum_mul_left, ← hin1.tsum_add hin2]
      refine Summable.tsum_le_tsum (fun u ↦ ?_)
        (((summable_lag_abs' hψ).1.comp_injective (Prod.mk_left_injective h)).mul_left _)
        (hin1.add hin2)
      have htri : |(h m₀ : ℝ)| ≤ |((u + h m₀ : ℤ) : ℝ)| + |(u : ℝ)| := by
        rw [show (h m₀ : ℝ) = ↑(u + h m₀) - ↑u by push_cast; ring]; exact abs_sub _ _
      have hnonneg : 0 ≤ |ψ u| * ∏ i : Fin m, |ψ (u + h i)| :=
        mul_nonneg (abs_nonneg _) (prod_nonneg fun _ _ ↦ abs_nonneg _)
      refine (mul_le_mul_of_nonneg_right htri hnonneg).trans_eq ?_
      rw [← mul_prod_erase univ (fun i ↦ |ψ (u + h i)|) (Finset.mem_univ m₀),
        ← mul_prod_erase univ (fun i ↦ g i (u + h i)) (Finset.mem_univ m₀),
        show ∏ i ∈ univ.erase m₀, g i (u + h i) = ∏ i ∈ univ.erase m₀, |ψ (u + h i)| from
          prod_congr rfl fun _ hi ↦ by simp [g, ne_of_mem_erase hi]]
      simp only [g, ↓reduceIte]; ring
    have hsumm := Summable.of_nonneg_of_le
      (fun h ↦ mul_nonneg (abs_nonneg _) (filterBlockAbsConv_nonneg ψ h)) hpt (hfib1_s.add hfib2_s)
    refine ⟨hsumm, (Summable.tsum_le_tsum hpt hsumm (hfib1_s.add hfib2_s)).trans_eq ?_⟩
    rw [hfib1_s.tsum_add hfib2_s, hfib1_eq, hfib2_eq, heq1,
      ← mul_prod_erase univ _ (Finset.mem_univ m₀),
      show (∏ i ∈ univ.erase m₀, ∑' j : ℤ, g i j) = ∏ _ ∈ univ.erase m₀, ∑' j : ℤ, |ψ j| from
        prod_congr rfl fun _ hi ↦ by simp [g, ne_of_mem_erase hi],
      prod_const, card_erase_of_mem (Finset.mem_univ m₀), heq2, prod_const, card_univ,
      Fintype.card_fin]
    simp only [g, ↓reduceIte]
    rcases m with _ | m; · exact Fin.elim0 m₀
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hsum_s : Summable fun h : Fin m → ℤ ↦
      (∑ i : Fin m, |(h i : ℝ)|) * filterBlockAbsConv ψ h := by
    simp_rw [sum_mul]
    exact summable_sum fun i _ ↦ (hcoord i).1
  refine ⟨hsum_s, ?_⟩
  simp_rw [sum_mul]
  rw [Summable.tsum_finsetSum fun i _ ↦ (hcoord i).1]
  exact (sum_le_sum fun i _ ↦ (hcoord i).2).trans_eq (by simp [mul_assoc, mul_comm])

/-- Pure-filter finite-sample block DFT sum over `Fin (m + 1) → Icc 1 T`. -/
noncomputable def filterDFTBlockSumFin {m : ℕ} (ψ : ℤ → ℝ) (T : ℕ) (ξ : Fin (m + 1) → ℝ) : ℂ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.Icc 1 T),
    (∏ j : Fin (m + 1), cexp (-I * (ξ j : ℂ) * (f j : ℂ))) *
      ((∑' v : ℤ, ∏ j : Fin (m + 1), ψ ((f j : ℤ) - v) : ℝ) : ℂ)

/-- Pure-filter block norm bound constant. -/
noncomputable def filterBlockNorm (ψ : ℤ → ℝ) (m : ℕ) : ℝ :=
  max ((∑' j : ℤ, |ψ j|) ^ (m + 1))
    (4 * (m : ℝ) * (∑' j : ℤ, |ψ j|) ^ m * (∑' j : ℤ, |(j : ℝ)| * |ψ j|))

lemma filterBlockNorm_nonneg (ψ : ℤ → ℝ) (m : ℕ) : 0 ≤ filterBlockNorm ψ m :=
  le_max_of_le_left (pow_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) _)

private lemma filterDFTBlockSumFin_eq_tsum {m T : ℕ} (ψ : ℤ → ℝ) (ξ : Fin (m + 1) → ℝ) :
    filterDFTBlockSumFin ψ T ξ =
      ∑' h : Fin m → ℤ, (filterBlockConv ψ h : ℂ) *
        cexp (-I * ∑ i : Fin m, (h i : ℂ) * (ξ i.castSucc : ℂ)) *
          ∑ t ∈ lagSampleInterval T h, cexp (-I * ((∑ j, ξ j : ℝ) : ℂ) * (t : ℂ)) := by
  let box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(T : ℤ)) (T : ℤ)
  have hconv_eq (f : Fin (m + 1) → ℕ) :
      (∑' v : ℤ, ∏ j : Fin (m + 1), ψ ((f j : ℤ) - v)) =
        filterBlockConv ψ (fun i : Fin m ↦ (f i.castSucc : ℤ) - (f (Fin.last m) : ℤ)) := by
    rw [filterBlockConv, ← (Equiv.subLeft (f (Fin.last m) : ℤ)).tsum_eq
      (fun v ↦ ∏ j : Fin (m + 1), ψ ((f j : ℤ) - v))]
    refine tsum_congr fun u ↦ ?_
    simp only [Equiv.subLeft_apply]
    rw [Fin.prod_univ_castSucc, mul_comm _ (ψ ((f (Fin.last m) : ℤ) - _))]
    exact congrArg₂ (· * ·) (congrArg ψ (by ring))
      (prod_congr rfl fun i _ ↦ congrArg ψ (by ring))
  have hbij : filterDFTBlockSumFin ψ T ξ =
      ∑ p ∈ box.sigma (lagSampleInterval T), (filterBlockConv ψ p.1 : ℂ) *
        cexp (-I * ∑ i : Fin m, (p.1 i : ℂ) * (ξ i.castSucc : ℂ)) *
        cexp (-I * ((∑ j, ξ j : ℝ) : ℂ) * (p.2 : ℂ)) := by
    rw [filterDFTBlockSumFin]
    refine sum_bij (fun f _ ↦ ⟨fun i : Fin m ↦ (f i.castSucc : ℤ) - (f (Fin.last m) : ℤ),
        (f (Fin.last m) : ℤ)⟩)
      (fun f hf ↦ by
        rw [mem_sigma, Fintype.mem_piFinset, lagSampleInterval_def, mem_filter]
        dsimp only
        have hlast := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf (Fin.last m))
        refine ⟨fun i ↦ Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr (by omega), fun i ↦ ?_⟩ <;>
          (have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hf i.castSucc); omega))
      (fun f₁ _ f₂ _ hEq ↦ by
        obtain ⟨hh, ht⟩ := Sigma.mk.inj_iff.mp hEq
        ext j; refine Fin.lastCases (Int.ofNat.inj (eq_of_heq ht)) (fun i ↦ ?_) j
        have := congrFun hh i; have := Int.ofNat.inj (eq_of_heq ht); omega)
      (fun p hp ↦ by
        rw [mem_sigma, lagSampleInterval_def, mem_filter] at hp
        obtain ⟨_, htI, hall⟩ := hp; rw [Finset.mem_Icc] at htI
        refine ⟨Fin.snoc (fun i : Fin m ↦ (p.2 + p.1 i).toNat) p.2.toNat,
          Fintype.mem_piFinset.mpr fun j ↦ Fin.lastCases (by simp [Finset.mem_Icc]; omega)
            (fun i ↦ by have := hall i; simp [Finset.mem_Icc]; omega) j,
          Sigma.ext (funext fun i ↦ by have := hall i; simp; omega) (heq_of_eq (by simp; omega))⟩)
      (fun f _ ↦ by
        rw [hconv_eq f, ← exp_sum, mul_comm _ (filterBlockConv ψ _ : ℂ), mul_assoc, ← exp_add]
        congr 1; rw [Fin.sum_univ_castSucc]; congr 1; push_cast
        simp only [mul_add, add_mul, sum_mul, mul_sum, Fin.sum_univ_castSucc, ← add_assoc,
          ← sum_add_distrib]
        congr 1; exact sum_congr rfl fun _ _ ↦ by ring)
  rw [hbij, sum_sigma, tsum_eq_sum (s := box) fun h hh ↦ by
    have hmt : lagSampleInterval T h = ∅ := by
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, T ≤ (h i).natAbs := by
        by_contra hall; push Not at hall
        exact hh (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr (by have := hall i; omega))
      rw [lagSampleInterval_def, filter_eq_empty_iff]
      intro t ht hall; have htI := Finset.mem_Icc.mp ht; have hiI := hall i₀; omega
    rw [hmt, sum_empty, mul_zero]]
  exact sum_congr rfl fun _ _ ↦ by dsimp only; rw [← mul_sum]

theorem norm_filterDFTBlockSumFin_le {m T : ℕ} (hT : 1 ≤ T) {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|) {ξ : Fin (m + 1) → ℝ}
    (hgrid : ∀ j : Fin (m + 1), ∃ ℓ : ℤ, ξ j = angularFourierFreq T ℓ) : by
    classical
    exact ‖filterDFTBlockSumFin ψ T ξ‖ ≤
      (if ∃ q : ℤ, ∑ j, ξ j = 2 * Real.pi * (q : ℝ) then (T : ℝ) else 1) *
        filterBlockNorm ψ m := by
  classical
  have hψ := summable_abs_of_summable_int_abs_mul hψ1
  rw [filterDFTBlockSumFin_eq_tsum]
  let Λ : ℝ := ∑ j, ξ j
  have hcexp_norm (h : Fin m → ℤ) :
      ‖cexp (-I * ∑ i : Fin m, (h i : ℂ) * (ξ i.castSucc : ℂ))‖ = 1 := by
    rw [show -I * ∑ i : Fin m, (h i : ℂ) * (ξ i.castSucc : ℂ) =
      ((-∑ i : Fin m, (h i : ℝ) * ξ i.castSucc : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  have hdir_norm (t : ℤ) : ‖cexp (-I * (Λ : ℂ) * (t : ℂ))‖ = 1 := by
    rw [show -I * (Λ : ℂ) * (t : ℂ) = ((-(Λ * (t : ℝ)) : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_ofReal_mul_I]
  by_cases hres : ∃ q : ℤ, ∑ j, ξ j = 2 * Real.pi * (q : ℝ)
  · rw [ite_eq_left hres]
    have hpt (h : Fin m → ℤ) :
        ‖(filterBlockConv ψ h : ℂ) * cexp (-I * ∑ i : Fin m, (h i : ℂ) * (ξ i.castSucc : ℂ)) *
            ∑ t ∈ lagSampleInterval T h, cexp (-I * (Λ : ℂ) * (t : ℂ))‖ ≤
          (T : ℝ) * filterBlockAbsConv ψ h := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcexp_norm, mul_one]
      have hcard : ‖∑ t ∈ lagSampleInterval T h, cexp (-I * (Λ : ℂ) * (t : ℂ))‖ ≤ (T : ℝ) := by
        have hsub : lagSampleInterval T h ⊆ Finset.Icc (1 : ℤ) (T : ℤ) := by
          rw [lagSampleInterval_def]; exact filter_subset _ _
        calc ‖∑ t ∈ lagSampleInterval T h, cexp (-I * (Λ : ℂ) * (t : ℂ))‖
            ≤ ∑ t ∈ lagSampleInterval T h, ‖cexp (-I * (Λ : ℂ) * (t : ℂ))‖ := norm_sum_le _ _
          _ = ((lagSampleInterval T h).card : ℝ) := by
            simp_rw [hdir_norm, sum_const, nsmul_eq_mul, mul_one]
          _ ≤ (T : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans (by simp [Int.card_Icc])
      exact (mul_le_mul (abs_filterBlockConv_le hψ h) hcard (norm_nonneg _)
        (filterBlockAbsConv_nonneg ψ h)).trans_eq (mul_comm _ _)
    obtain ⟨hs, heq⟩ := tsum_filterBlockAbsConv (m := m) hψ
    have hsum_le := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      hpt (hs.mul_left (T : ℝ)))).trans (Summable.tsum_le_tsum hpt
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hs.mul_left (T : ℝ)))
        (hs.mul_left (T : ℝ)))
    rw [tsum_mul_left, heq] at hsum_le
    exact hsum_le.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg T))
  · rw [ite_eq_right hres, one_mul]
    have hdir0 : ∑ t ∈ Finset.Icc (1 : ℤ) (T : ℤ), cexp (-I * (Λ : ℂ) * (t : ℂ)) = 0 := by
      have hsum_dir : oneSidedDirichlet T Λ =
          ∑ t ∈ Finset.Icc (1 : ℤ) (T : ℤ), cexp (-I * (Λ : ℂ) * (t : ℂ)) := by
        rw [oneSidedDirichlet_def]
        exact sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
          (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega) (fun _ _ _ _ hab ↦ Int.ofNat.inj hab)
          (fun t ht ↦ ⟨t.toNat, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at ht; omega),
            by rw [Finset.mem_Icc] at ht; omega⟩) (fun _ _ ↦ by simp)
      rw [← hsum_dir]
      have hΛ_grid : ∃ ℓ : ℤ, Λ = angularFourierFreq T ℓ := by
        refine ⟨∑ j, (hgrid j).choose, ?_⟩
        dsimp only [Λ]
        rw [sum_congr rfl fun j _ ↦ (hgrid j).choose_spec]
        simp [angularFourierFreq_def, ← sum_div, ← mul_sum]
      obtain ⟨ℓ, hℓ⟩ := hΛ_grid
      rw [hℓ, oneSidedDirichlet_angularFourierFreq hT, ite_eq_right]
      rintro ⟨q, hq⟩; refine hres ⟨q, ?_⟩
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change Λ = _
      rw [hℓ, hq, angularFourierFreq_def]; push_cast; field_simp [hT_ne]
    have hpt (h : Fin m → ℤ) :
        ‖(filterBlockConv ψ h : ℂ) * cexp (-I * ∑ i : Fin m, (h i : ℂ) * (ξ i.castSucc : ℂ)) *
            ∑ t ∈ lagSampleInterval T h, cexp (-I * (Λ : ℂ) * (t : ℂ))‖ ≤
          2 * ((∑ i : Fin m, |(h i : ℝ)|) * filterBlockAbsConv ψ h) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcexp_norm, mul_one]
      have hsub : lagSampleInterval T h ⊆ Finset.Icc (1 : ℤ) (T : ℤ) := by
        rw [lagSampleInterval_def]; exact filter_subset _ _
      have hsdiff_eq : ∑ t ∈ lagSampleInterval T h, cexp (-I * (Λ : ℂ) * (t : ℂ)) =
          -∑ t ∈ Finset.Icc (1 : ℤ) (T : ℤ) \ lagSampleInterval T h,
            cexp (-I * (Λ : ℂ) * (t : ℂ)) := by
        have hadd := sum_sdiff hsub (f := fun t : ℤ ↦ cexp (-I * (Λ : ℂ) * (t : ℂ)))
        rw [hdir0] at hadd; exact eq_neg_of_add_eq_zero_right hadd
      have hcard : ‖∑ t ∈ lagSampleInterval T h, cexp (-I * (Λ : ℂ) * (t : ℂ))‖ ≤
          2 * ∑ i : Fin m, |(h i : ℝ)| := by
        rw [hsdiff_eq, norm_neg]
        refine (norm_sum_le _ _).trans ?_
        simp_rw [hdir_norm, sum_const, nsmul_eq_mul, mul_one]
        exact (Nat.cast_le.mpr (card_sdiff_lagSampleInterval_le T h)).trans_eq (by
          push_cast; congr 1; exact sum_congr rfl fun _ _ ↦ by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs])
      exact (mul_le_mul (abs_filterBlockConv_le hψ h) hcard (norm_nonneg _)
        (filterBlockAbsConv_nonneg ψ h)).trans_eq (by ring)
    obtain ⟨hs, htsum⟩ := tsum_sum_abs_mul_filterBlockAbsConv_le (m := m) hψ1
    have hsum_le := (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      hpt (hs.mul_left 2))).trans (Summable.tsum_le_tsum hpt
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hs.mul_left 2)) (hs.mul_left 2))
    rw [tsum_mul_left] at hsum_le
    refine hsum_le.trans ((mul_le_mul_of_nonneg_left htsum zero_le_two).trans ?_)
    exact (le_max_right _ _).trans_eq' (by ring)

theorem complexJointCumulant_finset_sampleDFT_twoSidedLinearProcess_comp
    {α Ω : Type*} [DecidableEq α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) {B : Finset α} (hB : B.Nonempty)
    {η : α → ℝ → ℝ} (hη_meas : ∀ a ∈ B, Measurable (η a))
    (hη_lp : ∀ a ∈ B, MemLp (fun ω ↦ η a (ε 0 ω)) (B.card : ℝ≥0∞) P) (T : ℕ) (ξ : α → ℝ) :
    let m := B.card - 1
    let hk : m + 1 = B.card := Nat.sub_add_cancel (one_le_card.mpr hB)
    let e : Fin (m + 1) ≃ B := (Fin.castOrderIso hk).toEquiv.trans B.equivFin.symm
    complexJointCumulant B (fun a ↦
        sampleDFT T (twoSidedLinearProcess ψ (fun s ω ↦ η a (ε s ω))) (ξ a)) P =
      complexJointCumulant B (fun a ω ↦ (η a (ε 0 ω) : ℂ)) P *
        filterDFTBlockSumFin ψ T (fun j ↦ ξ (e j).1) := by
  intro m hk e
  have hmap_eq : ∀ (Z : α → Ω → ℂ),
      complexJointCumulant B Z P =
        complexJointCumulant Finset.univ (fun j : Fin (m + 1) ↦ Z (e j).1) P :=
    fun Z ↦ by
      have hB_eq : (Finset.univ : Finset (Fin (m + 1))).map
          (e.toEmbedding.trans (Function.Embedding.subtype _)) = B := by
        ext u; simp only [Finset.mem_map, Finset.mem_univ, true_and,
          Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hu ↦ ⟨e.symm ⟨u, hu⟩, by simp⟩⟩
      conv_lhs => rw [← hB_eq, complexJointCumulant_map]
      rfl
  rw [hmap_eq, hmap_eq (fun a ω ↦ (η a (ε 0 ω) : ℂ))]
  let Y (j : Fin (m + 1)) :=
    twoSidedLinearProcess ψ (fun s ω ↦ η (e j).1 (ε s ω))
  have hY_lp (j : Fin (m + 1)) (n : ℕ) (_ : n ∈ Finset.Icc 1 T) :
      MemLp (fun ω ↦ (Y j (n : ℤ) ω : ℂ)) (Fintype.card (Fin (m + 1)) : ℝ≥0∞) P := by
    rw [Fintype.card_fin, hk]
    exact (memLp_twoSidedLinearProcess (by exact_mod_cast (one_le_card.mpr hB))
      (hε.comp (hη_meas _ (e j).2)) (hη_lp _ (e j).2) hψ (n : ℤ)).ofReal
  have hs_eq : (fun (j : Fin (m + 1)) (ω : Ω) ↦ sampleDFT T (Y j) (ξ (e j).1) ω) =
      fun j ω ↦ ∑ n ∈ Finset.Icc 1 T,
        cexp (-I * (ξ (e j).1 : ℂ) * (n : ℂ)) * (Y j (n : ℤ) ω : ℂ) := by
    ext j ω; simp only [sampleDFT_def]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs_eq, complexJointCumulant_finsetSum_of_memLp _ _ _ hY_lp, filterDFTBlockSumFin, mul_sum]
  refine sum_congr rfl fun f _ ↦ ?_
  have hcjc := complexJointCumulant_twoSidedLinearProcess_comp (m := m + 1) (by omega) hε
    (fun j ↦ hη_meas _ (e j).2) (fun j ↦ by
      have h_lp := hη_lp (e j).1 (e j).2
      rwa [← hk] at h_lp)
    (fun _ ↦ hψ) (fun j ↦ (f j : ℤ))
  rw [hcjc]; ring

end FilterBlockBound

section ProductMeanExpansion

/-- Mixed-process polyspectral mean estimator where coordinate `j` of the product DFT comes from
process `Y j`. -/
noncomputable def prodMeanEst {k T : ℕ} {Ω : Type*} (Y : Fin (k + 1) → ℤ → Ω → ℝ)
    (g : (Fin k → ℝ) → ℂ) (ω : Ω) : ℂ :=
  ((2 * Real.pi : ℂ) ^ k / (T : ℂ) ^ (k + 1)) *
    ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
      (∏ j : Fin (k + 1), sampleDFT T (Y j) (zeroSumAugment θ j) ω) * g θ *
        (nonResonantIndicator θ : ℂ)
theorem prodMeanEst_def {k T : ℕ} {Ω : Type*} (Y : Fin (k + 1) → ℤ → Ω → ℝ)
    (g : (Fin k → ℝ) → ℂ) (ω : Ω) :
    prodMeanEst (T := T) Y g ω =
      ((2 * Real.pi : ℂ) ^ k / (T : ℂ) ^ (k + 1)) *
        ∑ θ ∈ Fintype.piFinset (fun _ : Fin k ↦ angularFourierGrid T),
          (∏ j : Fin (k + 1), sampleDFT T (Y j) (zeroSumAugment θ j) ω) * g θ *
            (nonResonantIndicator θ : ℂ) := rfl

lemma memLp_prodMeanEst {k T : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℕ} (hr : 1 ≤ r)
    {Y : Fin (k + 1) → ℤ → Ω → ℝ}
    (hY : ∀ j t, MemLp (Y j t) ((r * (k + 1) : ℕ) : ℝ≥0∞) P) (g : (Fin k → ℝ) → ℂ) :
    MemLp (prodMeanEst (T := T) Y g) (r : ℝ≥0∞) P := by
  have hsum_inv : ((r : ℝ≥0∞))⁻¹ = ∑ _j : Fin (k + 1), (((r * (k + 1) : ℕ) : ℝ≥0∞))⁻¹ := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr k.succ_ne_zero)
        (ENNReal.natCast_ne_top _), mul_one]
  have hinv_eq : (r : ℝ≥0∞) = (∑ _j : Fin (k + 1), (((r * (k + 1) : ℕ) : ℝ≥0∞))⁻¹)⁻¹ := by
    rw [← hsum_inv, inv_inv]
  have hprod (θ : Fin k → ℝ) :
      MemLp (fun ω ↦ ∏ j : Fin (k + 1), sampleDFT T (Y j) (zeroSumAugment θ j) ω)
        (r : ℝ≥0∞) P := by
    rw [hinv_eq]
    exact MemLp.fun_prod fun j _ ↦ memLp_sampleDFT (hY j) T (zeroSumAugment θ j)
  exact (memLp_finsetSum _ fun θ _ ↦ ((hprod θ).mul_const _).mul_const _).const_mul _

theorem mul_complexJointCumulant_prodMeanEst_eq_sum {k T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Fin (k + 1) → ℤ → Ω → ℝ}
    (hmean : ∀ j, IsZeroMean (Y j) P)
    (hY : ∀ j, IsMomentStationaryUpTo (2 * (k + 1)) (Y j) P)
    (g : (Fin k → ℝ) → ℂ) : by
      classical
      exact (
        let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
        let indecGE2 : Finset (Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))) :=
          (Finset.univ.filter (IsIndecomposablePartition (twoRowFinpartition
            (Nat.succ_pos k) (Nat.succ_pos k)))).filter fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card
        (T : ℂ) * complexJointCumulant Finset.univ
            ![prodMeanEst (T := T) Y g, fun ω ↦ conj (prodMeanEst (T := T) Y g ω)] P =
          ((2 * Real.pi : ℂ) ^ (k + k) / (T : ℂ) ^ (k + k + 1)) *
            ∑ ν ∈ indecGE2, ∑ p ∈ ((Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T) ×ˢ
                (Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T)).filter
                (fun p ↦ isNonResonantFreq p.1 ∧ isNonResonantFreq p.2),
              (g p.1 * conj (g p.2) * ((nonResonantIndicator p.1 *
                  nonResonantIndicator p.2 : ℝ) : ℂ)) *
                ∏ B ∈ ν.parts, complexJointCumulant B (fun e ↦
                  sampleDFT T (Sum.elim Y Y e) (crossSignedFreq sgn p.1 p.2 e)) P) := by
  classical
  let sgn : Fin 2 → Bool := fun a ↦ decide (a = 1)
  let fGrid1 := Fintype.piFinset fun _ : Fin k ↦ angularFourierGrid T
  let indec : Finset (Finpartition (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1)))) :=
    Finset.univ.filter (IsIndecomposablePartition (twoRowFinpartition
      (Nat.succ_pos k) (Nat.succ_pos k)))
  let indecGE2 := indec.filter fun ν ↦ ∀ B ∈ ν.parts, 2 ≤ B.card
  let wProd (p : (Fin k → ℝ) × (Fin k → ℝ)) : ℂ :=
    g p.1 * conj (g p.2) * ((nonResonantIndicator p.1 * nonResonantIndicator p.2 : ℝ) : ℂ)
  let kBlk (p : (Fin k → ℝ) × (Fin k → ℝ)) (B : Finset (Fin (k + 1) ⊕ Fin (k + 1))) : ℂ :=
    complexJointCumulant B (fun e ↦ sampleDFT T (Sum.elim Y Y e) (crossSignedFreq sgn p.1 p.2 e)) P
  let κ := (Fin k → ℝ) ⊕ (Fin k → ℝ)
  let J : Fin 2 → Finset κ
    | 0 => fGrid1.map ⟨Sum.inl, Sum.inl_injective⟩
    | 1 => fGrid1.map ⟨Sum.inr, Sum.inr_injective⟩
  let c₀ : ℂ := (2 * Real.pi : ℂ) ^ k / (T : ℂ) ^ (k + 1)
  let c (a : Fin 2) (u : κ) : ℂ :=
    if a = 0 then Sum.elim (fun θ ↦ c₀ * (g θ * (nonResonantIndicator θ : ℂ))) (fun _ ↦ 0) u
    else Sum.elim (fun _ ↦ 0) (fun φ ↦ c₀ * (conj (g φ) * (nonResonantIndicator φ : ℂ))) u
  let W (a : Fin 2) (u : κ) (ω : Ω) : ℂ :=
    if a = 0 then Sum.elim (fun θ ↦ ∏ j : Fin (k + 1), sampleDFT T (Y j) (zeroSumAugment θ j) ω)
      (fun _ ↦ 0) u
    else Sum.elim (fun _ ↦ 0) (fun φ ↦ ∏ d : Fin (k + 1),
      sampleDFT T (Y d) (-zeroSumAugment φ d) ω) u
  have hZ_eq : (![prodMeanEst (T := T) Y g,
      fun ω ↦ conj (prodMeanEst (T := T) Y g ω)] : Fin 2 → Ω → ℂ) =
      fun a ω ↦ ∑ u ∈ J a, c a u * W a u ω := by
    ext a ω; fin_cases a
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, prodMeanEst, J, sum_map,
        Function.Embedding.coeFn_mk, c, W, c₀, mul_sum, ↓reduceIte, Sum.elim_inl, fGrid1]
      exact sum_congr rfl fun θ _ ↦ by ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, J, sum_map,
        Function.Embedding.coeFn_mk, c, W, c₀, prodMeanEst, map_mul, map_div₀, map_pow,
        Complex.conj_ofNat, Complex.conj_ofReal, Complex.conj_natCast, map_sum, map_prod,
        conj_sampleDFT, mul_sum, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, Sum.elim_inr,
        fGrid1]
      exact sum_congr rfl fun φ _ ↦ by ring
  have hW_int : ∀ f ∈ Fintype.piFinset J, ∀ B : Finset (Fin 2), B.Nonempty →
      Integrable (fun ω ↦ ∏ i ∈ B, W i (f i) ω) P := fun f hf B hB ↦ by
    obtain ⟨θ, _, hθ⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hf 0)
    obtain ⟨φ, _, hφ⟩ := Finset.mem_map.mp (Fintype.mem_piFinset.mp hf 1)
    let Zf : (Fin (k + 1) ⊕ Fin (k + 1)) → Ω → ℂ :=
      fun e ω ↦ sampleDFT T (Sum.elim Y Y e) (crossSignedFreq sgn θ φ e) ω
    have hZf_mem : ∀ e ∈ (Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))),
        MemLp (Zf e) ((Finset.univ : Finset (Fin (k + 1) ⊕ Fin (k + 1))).card : ℝ≥0∞) P :=
      fun e _ ↦ by
        rw [card_univ, Fintype.card_sum, Fintype.card_fin,
          show k + 1 + (k + 1) = 2 * (k + 1) by ring]
        rcases e with c | d
        · exact memLp_sampleDFT (fun t ↦ (hY c).memLp t) T _
        · exact memLp_sampleDFT (fun t ↦ (hY d).memLp t) T _
    have hW0 (ω : Ω) : W 0 (f 0) ω = ∏ e ∈ crossTwoRowRows k k 0, Zf e ω := by
      have h0 : f 0 = Sum.inl θ := hθ.symm
      rw [h0]; simp only [W, ↓reduceIte, Sum.elim_inl, crossTwoRowRows_zero, prod_map,
        Function.Embedding.coeFn_mk]
      exact prod_congr rfl fun j _ ↦ by simp [Zf, sgn]
    have hW1 (ω : Ω) : W 1 (f 1) ω = ∏ e ∈ crossTwoRowRows k k 1, Zf e ω := by
      have h1 : f 1 = Sum.inr φ := hφ.symm
      rw [h1]; simp only [W, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, Sum.elim_inr,
        crossTwoRowRows_one, prod_map, Function.Embedding.coeFn_mk]
      exact prod_congr rfl fun d _ ↦ by simp [Zf, sgn]
    have hprod_eq (ω : Ω) : (∏ i ∈ B, W i (f i) ω) =
        ∏ e ∈ B.biUnion (crossTwoRowRows k k), Zf e ω := by
      rw [prod_biUnion fun a _ b _ hab ↦ crossTwoRowRows_disj k k hab]
      refine prod_congr rfl fun i _ ↦ ?_
      fin_cases i; exacts [hW0 ω, hW1 ω]
    simp_rw [hprod_eq]
    have hBne : (B.biUnion (crossTwoRowRows k k)).Nonempty :=
      let ⟨i₀, hi₀⟩ := hB; let ⟨e₀, he₀⟩ := crossTwoRowRows_ne k k i₀
      ⟨e₀, Finset.mem_biUnion.mpr ⟨i₀, hi₀, he₀⟩⟩
    exact integrable_prod_of_memLp hZf_mem (Finset.subset_univ _) hBne
  have hsum := complexJointCumulant_finsetSum J c W hW_int
  let pairEmbFun : ((Fin k → ℝ) × (Fin k → ℝ)) → Fin 2 → κ :=
    fun p a ↦ if a = 0 then Sum.inl p.1 else Sum.inr p.2
  let pairEmb : ((Fin k → ℝ) × (Fin k → ℝ)) ↪ (Fin 2 → κ) :=
    ⟨pairEmbFun, fun p₁ p₂ h ↦ by
      have h0 : pairEmbFun p₁ 0 = pairEmbFun p₂ 0 := congrFun h 0
      have h1 : pairEmbFun p₁ 1 = pairEmbFun p₂ 1 := congrFun h 1
      change Sum.inl p₁.1 = Sum.inl p₂.1 at h0; change Sum.inr p₁.2 = Sum.inr p₂.2 at h1
      exact Prod.ext (Sum.inl.inj h0) (Sum.inr.inj h1)⟩
  have hpe0 (p : (Fin k → ℝ) × (Fin k → ℝ)) : pairEmb p 0 = Sum.inl p.1 := rfl
  have hpe1 (p : (Fin k → ℝ) × (Fin k → ℝ)) : pairEmb p 1 = Sum.inr p.2 := rfl
  have himg : Fintype.piFinset J = (fGrid1 ×ˢ fGrid1).map pairEmb := by
    ext f; simp only [Fintype.mem_piFinset, Finset.mem_map, mem_product]
    refine ⟨fun hf ↦ ?_, ?_⟩
    · obtain ⟨θ, hθ, h0⟩ := Finset.mem_map.mp (hf 0)
      obtain ⟨φ, hφ, h1⟩ := Finset.mem_map.mp (hf 1)
      refine ⟨(θ, φ), ⟨hθ, hφ⟩, funext fun a ↦ ?_⟩
      fin_cases a
      · exact (hpe0 (θ, φ)).trans h0
      · exact (hpe1 (θ, φ)).trans h1
    · rintro ⟨⟨θ, φ⟩, ⟨hθ, hφ⟩, rfl⟩ a
      fin_cases a
      · exact Finset.mem_map.mpr ⟨θ, hθ, (hpe0 (θ, φ)).symm⟩
      · exact Finset.mem_map.mpr ⟨φ, hφ, (hpe1 (θ, φ)).symm⟩
  rw [hZ_eq, hsum, himg, sum_map]
  have hc_prod (p : (Fin k → ℝ) × (Fin k → ℝ)) :
      ∏ i : Fin 2, c i (pairEmb p i) = (c₀ * c₀) * wProd p := by
    rw [Fin.prod_univ_two, hpe0, hpe1]
    simp only [c, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Sum.elim_inl, Sum.elim_inr,
      wProd, ofReal_mul]
    ring
  have hW_prod (p : (Fin k → ℝ) × (Fin k → ℝ)) :
      complexJointCumulant Finset.univ (fun a ↦ W a (pairEmb p a)) P =
        ∑ ν ∈ indec, ∏ B ∈ ν.parts, kBlk p B := by
    have hcongr : complexJointCumulant Finset.univ (fun a ↦ W a (pairEmb p a)) P =
        complexJointCumulant Finset.univ (fun a ω ↦ ∏ e ∈ crossTwoRowRows k k a,
          sampleDFT T (Sum.elim Y Y e) (crossSignedFreq sgn p.1 p.2 e) ω) P :=
      complexJointCumulant_congr fun a _ ω ↦ by
        fin_cases a
        · change W 0 (pairEmb p 0) ω = ∏ e ∈ crossTwoRowRows k k 0,
            sampleDFT T (Sum.elim Y Y e) (crossSignedFreq sgn p.1 p.2 e) ω
          rw [hpe0]
          simp only [W, ↓reduceIte, Sum.elim_inl, crossTwoRowRows_zero, prod_map,
            Function.Embedding.coeFn_mk]
          exact prod_congr rfl fun j _ ↦ by simp [sgn]
        · change W 1 (pairEmb p 1) ω = ∏ e ∈ crossTwoRowRows k k 1,
            sampleDFT T (Sum.elim Y Y e) (crossSignedFreq sgn p.1 p.2 e) ω
          rw [hpe1]
          simp only [W, show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte, Sum.elim_inr,
            crossTwoRowRows_one, prod_map, Function.Embedding.coeFn_mk]
          exact prod_congr rfl fun d _ ↦ by simp [sgn]
    rw [hcongr, complexJointCumulant_prod_eq_sum_indecomposable (crossTwoRowRows k k)
      (crossTwoRowRows_disj k k) (crossTwoRowRows_ne k k)]
    refine Finset.sum_nbij (fun ν ↦ ν.copy (crossTwoRowRows_cov k k)) (fun ν hν ↦ ?_)
      (fun ν₁ _ ν₂ _ h ↦ Finpartition.ext <| by
        simpa [Finpartition.copy_parts] using congrArg Finpartition.parts h)
      (fun σ hσ ↦ ⟨σ.copy (crossTwoRowRows_cov k k).symm, ?_,
        Finpartition.ext <| by simp [Finpartition.copy_parts]⟩)
      fun ν _ ↦ rfl
    · refine mem_filter.mpr
        ⟨Finset.mem_univ _, (isIndecomposablePartition_crossTwoRow_iff k k _).mp ?_⟩
      simpa only [isIndecomposablePartition_iff, Finpartition.copy_parts] using (mem_filter.mp hν).2
    · refine Finset.mem_coe.mpr (mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hσ' := (isIndecomposablePartition_crossTwoRow_iff k k σ).mpr (mem_filter.mp hσ).2
      simpa only [isIndecomposablePartition_iff, Finpartition.copy_parts] using hσ'
  simp_rw [hc_prod, hW_prod, mul_assoc (c₀ * c₀), ← mul_sum, ← mul_assoc]
  have hpref : (T : ℂ) * (c₀ * c₀) = (2 * Real.pi : ℂ) ^ (k + k) / (T : ℂ) ^ (k + k + 1) := by
    have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [c₀]; rw [pow_add, pow_add]; field_simp [hT_ne]; ring
  rw [mul_assoc (T : ℂ) c₀ c₀, hpref]; congr 1
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_subset (s₁ := indecGE2) (fun ν hν ↦ (mem_filter.mp hν).1) fun ν hν hn ↦
    sum_eq_zero fun p _ ↦ by
      obtain ⟨B, hB, hBlt⟩ : ∃ B ∈ ν.parts, ¬ 2 ≤ B.card := by
        by_contra! h; exact hn (mem_filter.mpr ⟨hν, h⟩)
      have hB1 : B.card = 1 := by have := one_le_card.mpr (ν.nonempty_of_mem_parts hB); omega
      obtain ⟨e₀, rfl⟩ := card_eq_one.mp hB1
      refine mul_eq_zero_of_right _ (prod_eq_zero hB ?_)
      dsimp only [kBlk]
      rw [complexJointCumulant_singleton]
      rcases e₀ with c | d
      · simp only [Sum.elim_inl]
        rw [integral_sampleDFT ((hY c).mono (by omega : 1 ≤ 2 * (k + 1))), (hmean c) 0,
          Complex.ofReal_zero, zero_mul]
      · simp only [Sum.elim_inr]
        rw [integral_sampleDFT ((hY d).mono (by omega : 1 ≤ 2 * (k + 1))), (hmean d) 0,
          Complex.ofReal_zero, zero_mul]]
  refine sum_congr rfl fun ν _ ↦ (sum_subset (filter_subset _ _) fun p hp hpn ↦ ?_).symm
  rcases (by rw [mem_filter] at hpn; exact not_and_or.mp fun h ↦ hpn ⟨hp, h⟩ :
      ¬ isNonResonantFreq p.1 ∨ ¬ isNonResonantFreq p.2) with h1 | h2
  · simp [wProd, nonResonantIndicator_of_neg, h1]
  · simp [wProd, nonResonantIndicator_of_neg, h2]

end ProductMeanExpansion

end Papers.arxiv_2410_15187
