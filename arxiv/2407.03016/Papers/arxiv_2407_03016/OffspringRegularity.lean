module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.Offspring

/-!
# Offspring Regularity, Signed Masks, and Precedence Rules

Block-union identities, preservation of soul-sequence regularity under anti-order concatenation,
signed-mask and block-embedding calculus, and precedence rules F–J for offspring sequences,
formalized under standard Lean axioms.

## Main declarations

* `block_start_lt`, `block_end_lt`, `antiOrder_seqUnion_block_eq_seqFullUnion`,
  `antiOrder_seqUnion_block`, `antiOrder_mem_target`, `IsRegularSoulSeq.antiOrder`,
  `isRegularSoulSeq_antiOrder`: block index bounds, block-union recovery, target membership, and
  preservation of regularity under anti-order.
* `signedMask`, `signedMask_subset`, `signedMask_seqInter`, `signedMask_seqAdd`,
  `signedMask_seqBigAdd`, `cor3_2_5_A`, `cor3_2_5_B_pos`, `cor3_2_5_B_neg`, `cor3_2_5_C`,
  `cor3_2_5_D`, `cor3_2_5_E_pos`, `cor3_2_5_E_neg`, `cor3_2_5_E_lt`: signed parity mask
  $\mathbf{s}|_\eta$ and block-embedding calculus.
* `seqPrec_seqAdd_right_iff`, `seqPrec_seqAdd_left_iff`, `seqPrec_rule_F`, `seqPrec_seqBigAdd_iff`,
  `seqPrec_rule_G`, `seqPrec_rule_H`, `seqPrec_rule_I`, `seqPrec_blockEmbedPos_iff`,
  `seqPrec_seqRev_iff`, `seqPrec_blockEmbedNeg_iff`, `seqPrec_rule_J_pos`, `seqPrec_rule_J_neg`:
  additivity, ordering, separability, containment, and shifting rules for $\prec_{\mathbf{t}^A}$.

## Source correspondence

* Block union and regularity: `main.tex` lines 853–885.
* Signed masks and block-embedding calculus: lines 890–941.
* Precedence rules F–J: lines 944–964.

## Formalization Notes

* Additivity rule F in  (line 950) requires support orthogonality
  $r(i) = \emptyset \vee s(i) = \emptyset$ (`SeqOrthogonal`, line 1603) rather than pointwise
  disjointness $r(i) \cap s(i) = \emptyset$ (line 791); see
  `Papers/arxiv_2407_03016/OffspringConsistency.lean` for the genuine-carrier counterexample.
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. Block union and regularity of anti-order -/

/-- Start index `K * m'` of block `K` lies strictly below `M * m'`. -/
theorem block_start_lt {M m' : ℕ} (hm' : 0 < m') (K : Fin M) : K.val * m' < M * m' :=
  Nat.mul_lt_mul_of_pos_right K.isLt hm'

/-- End index `(K + 1) * m' - 1` of block `K` lies strictly below `M * m'`. -/
theorem block_end_lt {M m' : ℕ} (hm' : 0 < m') (K : Fin M) : (K.val + 1) * m' - 1 < M * m' := by
  have h1 : (K.val + 1) * m' ≤ M * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt K.isLt)
  have h2 : 0 < (K.val + 1) * m' := Nat.mul_pos (Nat.succ_pos K.val) hm'
  omega

private theorem exists_block_idx {M m' : ℕ} (K : Fin M) {idx : Fin (M * m')}
    (hb : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m') :
    ∃ k : Fin m', idx = ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ :=
  ⟨⟨idx.val - K.val * m', by rw [Nat.succ_mul] at hb; omega⟩, Fin.ext (by dsimp only; omega)⟩

private theorem blockEmbedPos_mem_bounds {M m' : ℕ} {K : Fin M} {p : Fin m' → Set Plane}
    {idx : Fin (M * m')} (hne : blockEmbedPos K p idx ≠ ∅) :
    K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m' :=
  blockEmbed_mem_bounds (ε := 1) (by rwa [blockEmbed_one])

private theorem blockEmbedNeg_mem_bounds {M m' : ℕ} {K : Fin M} {p : Fin m' → Set Plane}
    {idx : Fin (M * m')} (hne : blockEmbedNeg K p idx ≠ ∅) :
    K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m' :=
  blockEmbed_mem_bounds (ε := -1) (by rwa [blockEmbed_neg_one])

private theorem blockEmbedNeg_eq_empty_of_not_in_block {M m' : ℕ} (K : Fin M)
    (p : Fin m' → Set Plane) {idx : Fin (M * m')}
    (h : ¬ (K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m')) :
    blockEmbedNeg K p idx = ∅ := by
  rw [blockEmbedNeg_def]; exact blockEmbedPos_eq_empty_of_not_in_block K (seqRev p) h

/-- Each block segment `[(K * m'), ((K + 1) * m' - 1)]` of `antiOrder a` has union equal to
`seqFullUnion (a K)`. -/
theorem antiOrder_seqUnion_block_eq_seqFullUnion {M m' : ℕ} (hm' : 0 < m')
    (a : Fin M → Fin m' → Set Plane) (K : Fin M) :
    seqUnion (antiOrder a) ⟨K.val * m', block_start_lt hm' K⟩
      ⟨(K.val + 1) * m' - 1, block_end_lt hm' K⟩ = seqFullUnion (a K) := by
  rw [← seqFullUnion_seqRevIter K.val (a K)]
  ext x; simp only [mem_seqUnion_iff, mem_seqFullUnion_iff, Fin.le_def]; constructor
  · rintro ⟨idx, hlo, hhi, hx⟩
    have hpos : 0 < (K.val + 1) * m' := Nat.mul_pos (Nat.succ_pos K.val) hm'
    obtain ⟨k, hidx⟩ := exists_block_idx K ⟨hlo, by omega⟩
    rw [hidx, antiOrder_block_apply] at hx; exact ⟨k, hx⟩
  · rintro ⟨k, hx⟩
    refine ⟨⟨K.val * m' + k.val, mul_add_lt_mul K k⟩, Nat.le_add_right _ _, ?_, ?_⟩
    · dsimp only; rw [Nat.succ_mul]; have := k.isLt; omega
    · rwa [antiOrder_block_apply]

/-- For a filling `t'` on `τ`, each block segment of `antiOrder (fun K ↦ t' (t K, t₁ K))`
recovers the parent base `t K`. -/
theorem antiOrder_seqUnion_block {τ : Set (Set Plane × Set Plane)} {M m' : ℕ} (hm' : 0 < m')
    {t' : (Set Plane × Set Plane) → Fin m' → Set Plane} (hfill : IsFilling τ t')
    {t t₁ : Fin M → Set Plane} (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (K : Fin M) :
    seqUnion (antiOrder (fun L ↦ t' (t L, t₁ L))) ⟨K.val * m', block_start_lt hm' K⟩
      ⟨(K.val + 1) * m' - 1, block_end_lt hm' K⟩ = t K :=
  (antiOrder_seqUnion_block_eq_seqFullUnion hm' (fun L ↦ t' (t L, t₁ L)) K).trans
    ((isFilling_iff.mp hfill) (t K, t₁ K) (hτ K)).1.symm

/-- Every entry of the anti-order offspring pair lies in the target soul family `τ'`. -/
theorem antiOrder_mem_target {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) (idx : Fin (M * m')) :
    (antiOrder (fun K ↦ t' (t K, t₁ K)) idx, antiOrder (fun K ↦ t₁' (t K, t₁ K)) idx) ∈ τ' := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨_, _, hmem, _⟩
  have hm' : 0 < m' := pos_right_of_fin_mul idx
  let K : Fin M := ⟨idx.val / m', (Nat.div_lt_iff_lt_mul hm').mpr idx.isLt⟩
  let k : Fin m' := ⟨idx.val % m', Nat.mod_lt idx.val hm'⟩
  have hidx : idx = ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ := Fin.ext
    ((Nat.div_add_mod idx.val m').symm.trans (congrArg (· + _) (Nat.mul_comm m' _)))
  rw [hidx, antiOrder_block_apply, antiOrder_block_apply]
  rcases Nat.even_or_odd K.val with hK | hK
  · rw [seqRevIter_of_even hK, seqRevIter_of_even hK]; exact hmem (t K, t₁ K) (hτ K) k
  · rw [seqRevIter_of_odd hK, seqRevIter_of_odd hK, seqRev_apply, seqRev_apply]
    exact hmem (t K, t₁ K) (hτ K) k.rev

private theorem isRegularSoulSeq_cast {M₁ M₂ : ℕ} (h : M₁ = M₂) {t t₁ : Fin M₁ → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) :
    IsRegularSoulSeq (fun i : Fin M₂ ↦ t (Fin.cast h.symm i))
      (fun i : Fin M₂ ↦ t₁ (Fin.cast h.symm i)) := by subst h; exact hreg

private theorem antiOrder_step {α : Type*} {n m' : ℕ} (f : Fin (n + 1) → Fin m' → α) :
    (fun i : Fin ((n + 1) * m') ↦
      seqConcat (antiOrder fun K : Fin n ↦ f K.castSucc)
        (seqRevIter n (f (Fin.last n))) (Fin.cast (Nat.succ_mul n m') i)) = antiOrder f := by
  funext i; have hm' : 0 < m' := pos_right_of_fin_mul i
  by_cases hlt : i.val < n * m'
  · let K : Fin n := ⟨i.val / m', (Nat.div_lt_iff_lt_mul hm').mpr hlt⟩
    let k : Fin m' := ⟨i.val % m', Nat.mod_lt i.val hm'⟩
    have hi1 : (⟨(Fin.cast (Nat.succ_mul n m') i).val, hlt⟩ : Fin (n * m')) =
        ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ :=
      Fin.ext ((Nat.div_add_mod i.val m').symm.trans (congrArg (· + _) (Nat.mul_comm m' _)))
    have hi2 : i = ⟨K.castSucc.val * m' + k.val, mul_add_lt_mul K.castSucc k⟩ :=
      Fin.ext (by dsimp only [Fin.val_castSucc]; exact congrArg Fin.val hi1)
    rw [seqConcat_apply_lt _ _ hlt, hi1, antiOrder_block_apply]
    conv_rhs => rw [hi2, antiOrder_block_apply]
    simp only [Fin.val_castSucc]
  · have hge : n * m' ≤ i.val := Nat.le_of_not_lt hlt
    have hk_lt : i.val - n * m' < m' := by
      have h1 : i.val < n * m' + m' := Nat.succ_mul n m' ▸ i.isLt; omega
    let k : Fin m' := ⟨i.val - n * m', hk_lt⟩
    have hi2 : i = ⟨(Fin.last n).val * m' + k.val, mul_add_lt_mul (Fin.last n) k⟩ :=
      Fin.ext (by dsimp only [Fin.val_last, k]; omega)
    rw [seqConcat_apply_ge _ _ hge]
    conv_rhs => rw [hi2, antiOrder_block_apply]
    rfl

/-- Anti-order concatenation of regular blocks of length `m'` preserves regularity whenever
adjacent reversed/unreversed blocks match at their shared endpoint. -/
theorem IsRegularSoulSeq.antiOrder {M m' : ℕ} (hM : 0 < M) {a b : Fin M → Fin m' → Set Plane}
    (hblocks : ∀ K : Fin M, IsRegularSoulSeq (a K) (b K))
    (hjoin : ∀ (K : ℕ) (hK : K + 1 < M),
      lastEntry (Papers.arxiv_2407_03016.seqRevIter K (a ⟨K, Nat.lt_of_succ_lt hK⟩)) =
        firstEntry (Papers.arxiv_2407_03016.seqRevIter (K + 1) (a ⟨K + 1, hK⟩))) :
    IsRegularSoulSeq (Papers.arxiv_2407_03016.antiOrder a)
      (Papers.arxiv_2407_03016.antiOrder b) := by
  have hind : ∀ (n : ℕ) (_ : 0 < n) (hn : n ≤ M),
      let a' : Fin n → Fin m' → Set Plane := fun K ↦ a ⟨K.val, lt_of_lt_of_le K.isLt hn⟩
      let b' : Fin n → Fin m' → Set Plane := fun K ↦ b ⟨K.val, lt_of_lt_of_le K.isLt hn⟩
      IsRegularSoulSeq (Papers.arxiv_2407_03016.antiOrder a')
        (Papers.arxiv_2407_03016.antiOrder b') ∧
      lastEntry (Papers.arxiv_2407_03016.antiOrder a') =
        lastEntry (Papers.arxiv_2407_03016.seqRevIter (n - 1) (a ⟨n - 1, by omega⟩)) := by
    intro n; induction n with
    | zero => intro h0; exact absurd h0 (Nat.not_lt_zero 0)
    | succ n ih =>
      intro _ hn; dsimp only
      let a' : Fin (n + 1) → Fin m' → Set Plane := fun K ↦ a ⟨K.val, lt_of_lt_of_le K.isLt hn⟩
      let b' : Fin (n + 1) → Fin m' → Set Plane := fun K ↦ b ⟨K.val, lt_of_lt_of_le K.isLt hn⟩
      have hm' : 0 < m' := (hblocks ⟨0, Nat.zero_lt_of_lt hn⟩).pos
      have hlast : lastEntry (Papers.arxiv_2407_03016.antiOrder a') =
          lastEntry (Papers.arxiv_2407_03016.seqRevIter n (a ⟨n, hn⟩)) := by
        rw [lastEntry_of_pos (Nat.mul_pos (Nat.succ_pos n) hm'), lastEntry_of_pos hm']
        let K₀ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        let k₀ : Fin m' := ⟨m' - 1, Nat.sub_lt hm' zero_lt_one⟩
        have hidx : (⟨(n + 1) * m' - 1,
            Nat.sub_lt (Nat.mul_pos (Nat.succ_pos n) hm') zero_lt_one⟩ : Fin ((n + 1) * m')) =
            ⟨K₀.val * m' + k₀.val, mul_add_lt_mul K₀ k₀⟩ :=
          Fin.ext (by dsimp only [K₀, k₀]; rw [Nat.succ_mul]; omega)
        rw [hidx, antiOrder_block_apply]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · have hcast_eq : ∀ f : Fin 1 → Fin m' → Set Plane,
            (fun i : Fin (1 * m') ↦ f ⟨0, Nat.zero_lt_one⟩ (Fin.cast (Nat.one_mul m') i)) =
              Papers.arxiv_2407_03016.antiOrder f := fun f ↦ by
          funext i
          let k₀ : Fin m' := Fin.cast (Nat.one_mul m') i
          let K₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
          have hidx : i = ⟨K₀.val * m' + k₀.val, mul_add_lt_mul K₀ k₀⟩ :=
            Fin.ext (by dsimp only [K₀, k₀, Fin.val_cast]; omega)
          conv_rhs => rw [hidx, antiOrder_block_apply]
          exact (congrFun (seqRevIter_zero (f K₀)) k₀).symm
        have hreg1 := isRegularSoulSeq_cast (Nat.one_mul m').symm (hblocks ⟨0, hn⟩)
        rw [hcast_eq a', hcast_eq b'] at hreg1; exact ⟨hreg1, hlast⟩
      · obtain ⟨ih_reg, ih_last⟩ := ih hn0 (Nat.le_of_succ_le hn)
        have hfa : (fun K : Fin n ↦ a' K.castSucc) = fun K : Fin n ↦ a ⟨K.val, by omega⟩ := rfl
        have hlast_eq : lastEntry (Papers.arxiv_2407_03016.antiOrder
            fun K : Fin n ↦ a' K.castSucc) =
            firstEntry (Papers.arxiv_2407_03016.seqRevIter n (a' (Fin.last n))) := by
          rw [hfa, ih_last]
          have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn0
          have hj := hjoin (n - 1) (by omega)
          have h2 : a ⟨n - 1 + 1, by omega⟩ = a' (Fin.last n) :=
            congrArg a (Fin.ext (by dsimp only [Fin.val_last]; omega))
          rw [h2] at hj; simpa only [hsub] using hj
        have hreg_pre : IsRegularSoulSeq
            (Papers.arxiv_2407_03016.antiOrder fun K : Fin n ↦ a' K.castSucc)
            (Papers.arxiv_2407_03016.antiOrder fun K : Fin n ↦ b' K.castSucc) := ih_reg
        have hcat := isRegularSoulSeq_cast (Nat.succ_mul n m').symm
          (hreg_pre.concat ((hblocks ⟨n, hn⟩).seqRevIter n) hlast_eq)
        change IsRegularSoulSeq
          (fun i ↦ seqConcat (Papers.arxiv_2407_03016.antiOrder fun K : Fin n ↦ a' K.castSucc)
            (Papers.arxiv_2407_03016.seqRevIter n (a' (Fin.last n)))
            (Fin.cast (Nat.succ_mul n m') i))
          (fun i ↦ seqConcat (Papers.arxiv_2407_03016.antiOrder fun K : Fin n ↦ b' K.castSucc)
            (Papers.arxiv_2407_03016.seqRevIter n (b' (Fin.last n)))
            (Fin.cast (Nat.succ_mul n m') i)) at hcat
        rw [antiOrder_step a', antiOrder_step b'] at hcat
        exact ⟨hcat, hlast⟩
  exact (hind M hM (le_refl M)).1

/-- Regularity of the anti-order offspring sequence and recovery of parent bases as block unions. -/
theorem isRegularSoulSeq_antiOrder {τ τ' : Set (Set Plane × Set Plane)} {M m' : ℕ}
    {t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane}
    (hoff : IsOffspringOfSouls τ τ' m' t' t₁') {t t₁ : Fin M → Set Plane}
    (hreg : IsRegularSoulSeq t t₁) (hτ : ∀ K : Fin M, (t K, t₁ K) ∈ τ) :
    IsRegularSoulSeq (antiOrder (fun K ↦ t' (t K, t₁ K)))
      (antiOrder (fun K ↦ t₁' (t K, t₁ K))) ∧
    ∀ K : Fin M, seqUnion (antiOrder (fun L ↦ t' (t L, t₁ L)))
      ⟨K.val * m', block_start_lt (isOffspringOfSouls_iff.mp hoff).1 K⟩
      ⟨(K.val + 1) * m' - 1, block_end_lt (isOffspringOfSouls_iff.mp hoff).1 K⟩ = t K := by
  rcases isOffspringOfSouls_iff.mp hoff with ⟨hm'_pos, _, _, hpop, _, _, hfill⟩
  refine ⟨IsRegularSoulSeq.antiOrder hreg.pos
      (fun K ↦ (hpop (t K, t₁ K) (hτ K)).isRegularSoulSeq) ?_,
    fun K ↦ antiOrder_seqUnion_block hm'_pos hfill hτ K⟩
  intro K hK
  rcases Nat.mod_two_eq_zero_or_one K with hK0 | hK1
  · have hK_even : Even K := Nat.even_iff.mpr hK0
    rw [seqRevIter_of_even hK_even, seqRevIter_of_odd (hK_even.add_odd odd_one), firstEntry_seqRev]
    have hj : 2 * (K / 2) + 1 < M := by omega
    have hp0 : (⟨K, Nat.lt_of_succ_lt hK⟩ : Fin M) = ⟨2 * (K / 2), Nat.lt_of_succ_lt hj⟩ :=
      Fin.ext (by dsimp only; omega)
    have hp1 : (⟨K + 1, hK⟩ : Fin M) = ⟨2 * (K / 2) + 1, hj⟩ := Fin.ext (by dsimp only; omega)
    exact ((isFilling_iff.mp hfill) (t ⟨K, Nat.lt_of_succ_lt hK⟩, t₁ ⟨K, Nat.lt_of_succ_lt hK⟩)
      (hτ _)).2.2 (t ⟨K + 1, hK⟩, t₁ ⟨K + 1, hK⟩) (hτ _)
      (by rw [hp0, hp1]; exact isRegularSoulSeq_pair_eq hreg hj)
  · have hK_odd : Odd K := Nat.odd_iff.mpr hK1
    rw [seqRevIter_of_odd hK_odd, seqRevIter_of_even (hK_odd.add_odd odd_one), lastEntry_seqRev]
    have hj : 2 * (K / 2) + 2 < M := by omega
    have hp0 : (⟨K, Nat.lt_of_succ_lt hK⟩ : Fin M) = ⟨2 * (K / 2) + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hp1 : (⟨K + 1, hK⟩ : Fin M) = ⟨2 * (K / 2) + 2, hj⟩ := Fin.ext (by dsimp only; omega)
    exact ((isFilling_iff.mp hfill) (t ⟨K, Nat.lt_of_succ_lt hK⟩, t₁ ⟨K, Nat.lt_of_succ_lt hK⟩)
      (hτ _)).2.1 (t ⟨K + 1, hK⟩, t₁ ⟨K + 1, hK⟩) (hτ _)
      (by rw [hp0, hp1]; exact isRegularSoulSeq_core_eq hreg hj)

/-! ### 2. Signed mask and block-embedding calculus -/

/-- Signed parity restriction $\mathbf{s}|_\eta$ for $\eta \in \{1, -1\}$: `oddMask s` when
$\eta = 1$, `evenMask s` when $\eta = -1$, and the empty sequence otherwise. -/
def signedMask (η : ℤ) {n : ℕ} (s : Fin n → Set Plane) : Fin n → Set Plane :=
  if η = 1 then oddMask s else if η = -1 then evenMask s else fun _ ↦ ∅

theorem signedMask_def (η : ℤ) {n : ℕ} (s : Fin n → Set Plane) :
    signedMask η s = if η = 1 then oddMask s else if η = -1 then evenMask s else fun _ ↦ ∅ :=
  by rfl

@[simp] theorem signedMask_one {n : ℕ} (s : Fin n → Set Plane) :
    signedMask 1 s = oddMask s := by rw [signedMask_def]; simp

@[simp] theorem signedMask_neg_one {n : ℕ} (s : Fin n → Set Plane) :
    signedMask (-1) s = evenMask s := by rw [signedMask_def]; simp

private theorem signedMask_of_ne {η : ℤ} (h1 : η ≠ 1) (h2 : η ≠ -1) {n : ℕ}
    (s : Fin n → Set Plane) : signedMask η s = fun _ ↦ ∅ := by
  rw [signedMask_def]; simp [h1, h2]

/-- Every entry of `signedMask η s` is contained in the corresponding entry of `s`. -/
theorem signedMask_subset (η : ℤ) {n : ℕ} (s : Fin n → Set Plane) (k : Fin n) :
    signedMask η s k ⊆ s k := by
  rw [signedMask_def]; split_ifs
  · exact oddMask_subset s k
  · exact evenMask_subset s k
  · exact Set.empty_subset _

/-- Signed parity restriction commutes with pointwise set intersection `seqInter`. -/
theorem signedMask_seqInter (η : ℤ) {n : ℕ} (a : Set Plane) (s : Fin n → Set Plane) :
    signedMask η (seqInter a s) = seqInter a (signedMask η s) := by
  by_cases h1 : η = 1
  · subst h1; simp only [signedMask_one]; funext k
    rw [seqInter_apply, oddMask_def, oddMask_def, seqInter_apply]; split_ifs <;> simp
  by_cases h2 : η = -1
  · subst h2; simp only [signedMask_neg_one]; funext k
    rw [seqInter_apply, evenMask_def, evenMask_def, seqInter_apply]; split_ifs <;> simp
  rw [signedMask_of_ne h1 h2, signedMask_of_ne h1 h2]; funext k; simp [seqInter_apply]

/-- Signed parity restriction distributes over pointwise union `seqAdd`. -/
theorem signedMask_seqAdd (η : ℤ) {N : ℕ} (r s : Fin N → Set Plane) :
    signedMask η (seqAdd r s) = seqAdd (signedMask η r) (signedMask η s) := by
  by_cases h1 : η = 1
  · subst h1; simp only [signedMask_one]; funext idx
    rw [seqAdd_apply, oddMask_def, oddMask_def, oddMask_def, seqAdd_apply]; split_ifs <;> simp
  by_cases h2 : η = -1
  · subst h2; simp only [signedMask_neg_one]; funext idx
    rw [seqAdd_apply, evenMask_def, evenMask_def, evenMask_def, seqAdd_apply]; split_ifs <;> simp
  rw [signedMask_of_ne h1 h2, signedMask_of_ne h1 h2, signedMask_of_ne h1 h2]
  funext idx; simp [seqAdd_apply]

/-- Signed parity restriction distributes over indexed union `seqBigAdd`. -/
theorem signedMask_seqBigAdd (η : ℤ) {I_len N : ℕ} (f : Fin I_len → Fin N → Set Plane) :
    signedMask η (seqBigAdd f) = seqBigAdd (fun i ↦ signedMask η (f i)) := by
  by_cases h1 : η = 1
  · subst h1; simp only [signedMask_one]; funext idx
    rw [oddMask_def, seqBigAdd_apply, seqBigAdd_apply]; split_ifs with h <;> ext x <;>
      simp [oddMask_def, h]
  by_cases h2 : η = -1
  · subst h2; simp only [signedMask_neg_one]; funext idx
    rw [evenMask_def, seqBigAdd_apply, seqBigAdd_apply]; split_ifs with h <;> ext x <;>
      simp [evenMask_def, h]
  rw [signedMask_of_ne h1 h2]; funext idx; rw [seqBigAdd_apply]; ext x
  simp [signedMask_of_ne h1 h2]

/-- Equivalent sequences embed into reverse-equivalent sequences under opposite-sign block
embeddings. -/
theorem cor3_2_5_A {M m' : ℕ} {p q : Fin m' → Set Plane} (hpq : SeqEquiv p q)
    (K L : Fin M) : SeqRevEquiv (blockEmbedPos K p) (blockEmbedNeg L q) := by
  obtain ⟨e, he⟩ := seqEquiv_iff_orderIso.mp hpq
  let eL : { idx : Fin (M * m') // blockEmbedPos K p idx ≠ ∅ } ≃ { k : Fin m' // p k ≠ ∅ } :=
    { toFun := fun u ↦ have hb := blockEmbedPos_mem_bounds u.2
        let k : Fin m' := ⟨u.1.val - K.val * m', by rw [Nat.succ_mul] at hb; omega⟩
        ⟨k, by
          have hu : u.1 = ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩ :=
            Fin.ext (by dsimp only [k]; omega)
          have hval := u.2; rw [hu, blockEmbedPos_apply_self] at hval; exact hval⟩
      invFun := fun a ↦ ⟨⟨K.val * m' + a.1.val, mul_add_lt_mul K a.1⟩,
        by rw [blockEmbedPos_apply_self]; exact a.2⟩
      left_inv := fun u ↦ Subtype.ext (Fin.ext (by
        have := blockEmbedPos_mem_bounds u.2; dsimp only; omega))
      right_inv := fun a ↦ Subtype.ext (Fin.ext (by dsimp only; omega)) }
  let eR : { k : Fin m' // q k ≠ ∅ } ≃ { idx : Fin (M * m') // blockEmbedNeg L q idx ≠ ∅ } :=
    { toFun := fun b ↦ ⟨⟨L.val * m' + b.1.rev.val, mul_add_lt_mul L b.1.rev⟩,
        by rw [blockEmbedNeg_apply_self, Fin.rev_rev]; exact b.2⟩
      invFun := fun v ↦ have hb := blockEmbedNeg_mem_bounds v.2
        let kr : Fin m' := ⟨v.1.val - L.val * m', by rw [Nat.succ_mul] at hb; omega⟩
        ⟨kr.rev, by
          have hv : v.1 = ⟨L.val * m' + kr.val, mul_add_lt_mul L kr⟩ :=
            Fin.ext (by dsimp only [kr]; omega)
          have hval := v.2; rw [hv, blockEmbedNeg_apply_self] at hval; exact hval⟩
      left_inv := fun b ↦ Subtype.ext (by
        have hkr : (⟨(L.val * m' + b.1.rev.val) - L.val * m',
            by have := b.1.rev.isLt; omega⟩ : Fin m') = b.1.rev := Fin.ext (by dsimp only; omega)
        dsimp only; rw [hkr, Fin.rev_rev])
      right_inv := fun v ↦ Subtype.ext (Fin.ext (by
        have := blockEmbedNeg_mem_bounds v.2; dsimp only; rw [Fin.rev_rev]; dsimp only; omega)) }
  let equiv := (eL.trans e.toEquiv).trans eR
  refine seqRevEquiv_iff.mpr ⟨equiv, fun a b ↦ ?_, fun a ↦ ?_⟩
  · have := blockEmbedPos_mem_bounds a.2; have := blockEmbedPos_mem_bounds b.2
    have h1 : a < b ↔ eL a < eL b := by
      change a.1.val < b.1.val ↔ a.1.val - K.val * m' < b.1.val - K.val * m'; omega
    have h3 : e (eL a) < e (eL b) ↔ equiv b < equiv a := by
      change (e (eL a)).1.val < (e (eL b)).1.val ↔
        L.val * m' + (e (eL b)).1.rev.val < L.val * m' + (e (eL a)).1.rev.val
      simp only [Fin.val_rev]; have := (e (eL a)).1.isLt; have := (e (eL b)).1.isLt; omega
    exact h1.trans (e.lt_iff_lt.symm.trans h3)
  · have := blockEmbedPos_mem_bounds a.2
    have ha_eq : a.1 = ⟨K.val * m' + (eL a).1.val, mul_add_lt_mul K (eL a).1⟩ :=
      Fin.ext (by change a.1.val = K.val * m' + (a.1.val - K.val * m'); omega)
    have hval1 : blockEmbedPos K p a.1 = p (eL a).1 := by rw [ha_eq, blockEmbedPos_apply_self]
    have hval2 : blockEmbedNeg L q (equiv a).1 = q (e (eL a)).1 := by
      change blockEmbedNeg L q ⟨L.val * m' + (e (eL a)).1.rev.val,
        mul_add_lt_mul L (e (eL a)).1.rev⟩ = q (e (eL a)).1
      rw [blockEmbedNeg_apply_self, Fin.rev_rev]
    rw [hval1, hval2]; exact he (eL a)

/-- Positive block embedding preserves strict separation `p ≪ q`. -/
theorem cor3_2_5_B_pos {M m' : ℕ} {p q : Fin m' → Set Plane} (hpq : SeqStrictlySeparated p q)
    (K : Fin M) : SeqStrictlySeparated (blockEmbedPos K p) (blockEmbedPos K q) := by
  refine seqStrictlySeparated_iff.mpr fun idx₁ idx₂ hlt ↦ ?_
  by_cases h1 : blockEmbedPos K p idx₁ = ∅; · rw [h1]; exact areSeparated_empty_left _
  by_cases h2 : blockEmbedPos K q idx₂ = ∅; · rw [h2]; exact areSeparated_empty_right _
  obtain ⟨k₁, hidx1⟩ := exists_block_idx K (blockEmbedPos_mem_bounds h1)
  obtain ⟨k₂, hidx2⟩ := exists_block_idx K (blockEmbedPos_mem_bounds h2)
  rw [hidx1, blockEmbedPos_apply_self, hidx2, blockEmbedPos_apply_self]
  have hlt_val := Fin.lt_def.mp hlt; rw [hidx1, hidx2] at hlt_val; dsimp only at hlt_val
  exact seqStrictlySeparated_iff.mp hpq k₁ k₂ (Fin.lt_def.mpr (by omega))

/-- Negative block embedding reverses strict separation: `p ≪ q` implies
`q ↗_{-1}^K ≪ p ↗_{-1}^K`. -/
theorem cor3_2_5_B_neg {M m' : ℕ} {p q : Fin m' → Set Plane} (hpq : SeqStrictlySeparated p q)
    (K : Fin M) : SeqStrictlySeparated (blockEmbedNeg K q) (blockEmbedNeg K p) := by
  have hrev : SeqStrictlySeparated (seqRev q) (seqRev p) :=
    seqStrictlySeparated_iff.mpr fun k₁ k₂ hlt ↦ by
      rw [seqRev_apply, seqRev_apply, areSeparated_comm]
      exact seqStrictlySeparated_iff.mp hpq k₂.rev k₁.rev (Fin.lt_def.mpr (by
        simp only [Fin.val_rev]; have := Fin.lt_def.mp hlt; have := k₁.isLt
        have := k₂.isLt; omega))
  rw [blockEmbedNeg_def, blockEmbedNeg_def]; exact cor3_2_5_B_pos hrev K

/-- Signed block embedding commutes with set intersection and signed parity restriction. -/
theorem cor3_2_5_C {M m' : ℕ} (s : Set Plane) (ε η : ℤ) (K : Fin M) (p : Fin m' → Set Plane) :
    blockEmbed ε K (signedMask η (seqInter s p)) =
      seqInter s (blockEmbed ε K (signedMask η p)) := by
  rw [signedMask_seqInter]; funext idx; rw [seqInter_apply, blockEmbed_def, blockEmbed_def]
  split_ifs
  · rw [blockEmbedPos_def, blockEmbedPos_def]; split_ifs <;> simp [seqInter_apply]
  · rw [blockEmbedNeg_def, blockEmbedNeg_def, blockEmbedPos_def, blockEmbedPos_def]
    split_ifs <;> simp [seqInter_apply, seqRev_apply]
  · simp

private theorem blockEmbedPos_parity_eq {M m' : ℕ} (hm' : Even m') (K : Fin M)
    (p : Fin m' → Set Plane) (r : ℕ) :
    blockEmbedPos K (fun k ↦ if k.val % 2 = r then p k else ∅) =
      fun idx ↦ if idx.val % 2 = r then blockEmbedPos K p idx else ∅ := by
  obtain ⟨d, rfl⟩ := hm'; funext idx
  by_cases h_in : K.val * (d + d) ≤ idx.val ∧ idx.val < (K.val + 1) * (d + d)
  · obtain ⟨k, hidx⟩ := exists_block_idx K h_in
    have hmod : (K.val * (d + d) + k.val) % 2 = k.val % 2 := by
      have : K.val * (d + d) + k.val = 2 * (K.val * d) + k.val := by ring
      rw [this]; exact Nat.mul_add_mod_self_left 2 (K.val * d) k.val
    rw [hidx, blockEmbedPos_apply_self, blockEmbedPos_apply_self]; dsimp only; rw [hmod]
  · rw [blockEmbedPos_eq_empty_of_not_in_block K _ h_in,
      blockEmbedPos_eq_empty_of_not_in_block K _ h_in]; split_ifs <;> rfl

/-- For even block length `m'`, applying `signedMask η` before `blockEmbed ε K` equals applying
`signedMask (η * ε)` after `blockEmbed ε K`. -/
theorem cor3_2_5_D {M m' : ℕ} (hm' : Even m') {ε η : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hη : η = 1 ∨ η = -1) (K : Fin M) (p : Fin m' → Set Plane) :
    blockEmbed ε K (signedMask η p) = signedMask (η * ε) (blockEmbed ε K p) := by
  have hodd : ∀ q : Fin m' → Set Plane, blockEmbedPos K (oddMask q) = oddMask (blockEmbedPos K q) :=
    fun q ↦ by
      have h1 : oddMask q = fun k ↦ if k.val % 2 = 0 then q k else ∅ := funext (oddMask_def q)
      have h2 : oddMask (blockEmbedPos K q) =
          fun idx ↦ if idx.val % 2 = 0 then blockEmbedPos K q idx else ∅ := funext (oddMask_def _)
      rw [h1, h2]; exact blockEmbedPos_parity_eq hm' K q 0
  have heven : ∀ q : Fin m' → Set Plane,
      blockEmbedPos K (evenMask q) = evenMask (blockEmbedPos K q) := fun q ↦ by
    have h1 : evenMask q = fun k ↦ if k.val % 2 = 1 then q k else ∅ := funext (evenMask_def q)
    have h2 : evenMask (blockEmbedPos K q) =
        fun idx ↦ if idx.val % 2 = 1 then blockEmbedPos K q idx else ∅ := funext (evenMask_def _)
    rw [h1, h2]; exact blockEmbedPos_parity_eq hm' K q 1
  rcases hε with rfl | rfl <;> rcases hη with rfl | rfl
  · simp only [blockEmbed_one, signedMask_one, mul_one]; exact hodd p
  · simp only [blockEmbed_one, signedMask_neg_one, neg_mul, one_mul]; exact heven p
  · simp only [blockEmbed_neg_one, signedMask_one, mul_neg, mul_one, signedMask_neg_one]
    rw [blockEmbedNeg_def, blockEmbedNeg_def, ← evenMask_seqRev hm']; exact heven (seqRev p)
  · simp only [blockEmbed_neg_one, signedMask_neg_one, neg_mul_neg, mul_one, signedMask_one]
    rw [blockEmbedNeg_def, blockEmbedNeg_def, ← oddMask_seqRev hm']; exact hodd (seqRev p)

/-- Positive block embedding preserves support ordering `p < q`. -/
theorem cor3_2_5_E_pos {M m' : ℕ} {p q : Fin m' → Set Plane} (K : Fin M) :
    SeqBefore p q ↔ SeqBefore (blockEmbedPos K p) (blockEmbedPos K q) := by
  rw [seqBefore_iff, seqBefore_iff]; constructor
  · intro hpq idx₁ idx₂ h1 h2
    obtain ⟨k₁, hidx1⟩ := exists_block_idx K (blockEmbedPos_mem_bounds h1)
    obtain ⟨k₂, hidx2⟩ := exists_block_idx K (blockEmbedPos_mem_bounds h2)
    rw [hidx1, blockEmbedPos_apply_self] at h1; rw [hidx2, blockEmbedPos_apply_self] at h2
    have hk := Fin.lt_def.mp (hpq k₁ k₂ h1 h2)
    rw [hidx1, hidx2]; exact Fin.lt_def.mpr (by dsimp only; omega)
  · intro hpq k₁ k₂ h1 h2
    let idx₁ : Fin (M * m') := ⟨K.val * m' + k₁.val, mul_add_lt_mul K k₁⟩
    let idx₂ : Fin (M * m') := ⟨K.val * m' + k₂.val, mul_add_lt_mul K k₂⟩
    have hidx := Fin.lt_def.mp (hpq idx₁ idx₂
      (by dsimp only [idx₁]; rwa [blockEmbedPos_apply_self])
      (by dsimp only [idx₂]; rwa [blockEmbedPos_apply_self]))
    exact Fin.lt_def.mpr (by dsimp only [idx₁, idx₂] at hidx; omega)

/-- Negative block embedding reverses support ordering `p < q`. -/
theorem cor3_2_5_E_neg {M m' : ℕ} {p q : Fin m' → Set Plane} (K : Fin M) :
    SeqBefore p q ↔ SeqBefore (blockEmbedNeg K q) (blockEmbedNeg K p) := by
  have hrev : SeqBefore p q ↔ SeqBefore (seqRev q) (seqRev p) := by
    rw [seqBefore_iff, seqBefore_iff]; constructor
    · intro hpq k₁ k₂ h1 h2; rw [seqRev_apply] at h1 h2
      have hk := Fin.lt_def.mp (hpq k₂.rev k₁.rev h2 h1)
      simp only [Fin.val_rev] at hk; have := k₁.isLt; have := k₂.isLt
      exact Fin.lt_def.mpr (by omega)
    · intro hpq k₁ k₂ h1 h2
      have hk := Fin.lt_def.mp (hpq k₂.rev k₁.rev
        (by rw [seqRev_apply, Fin.rev_rev]; exact h2)
        (by rw [seqRev_apply, Fin.rev_rev]; exact h1))
      simp only [Fin.val_rev] at hk; have := k₁.isLt; have := k₂.isLt
      exact Fin.lt_def.mpr (by omega)
  rw [blockEmbedNeg_def, blockEmbedNeg_def]; exact hrev.trans (cor3_2_5_E_pos K)

/-- Any signed block embedding into block `K` strictly precedes any signed block embedding into
block `L` whenever `K < L`. -/
theorem cor3_2_5_E_lt {M m' : ℕ} {ε η : ℤ} {K L : Fin M} (hKL : K < L)
    (p q : Fin m' → Set Plane) : SeqBefore (blockEmbed ε K p) (blockEmbed η L q) :=
  seqBefore_iff.mpr fun _ _ h1 h2 ↦ by
    have hb1 := blockEmbed_mem_bounds h1; have hb2 := blockEmbed_mem_bounds h2
    have hmul : (K.val + 1) * m' ≤ L.val * m' :=
      Nat.mul_le_mul_right m' (Nat.succ_le_of_lt (Fin.lt_def.mp hKL))
    exact Fin.lt_def.mpr (by omega)

/-! ### 3. Rules F, G, H, I, J for `seqPrec` -/

private theorem seqPrec_iff_nonempty {N : ℕ} {base r s : Fin N → Set Plane} :
    seqPrec base r s ↔ ∀ k l : Fin N, k < l → r k ≠ ∅ → s l ≠ ∅ →
      r k = s l ∨ AreSeparated (r k) (s l) ∨
        r k ⊆ (⋃ i ∈ Finset.Ioo k l, base i) ∨ s l ⊆ (⋃ i ∈ Finset.Ioo k l, base i) := by
  rw [seqPrec_iff]; refine ⟨fun h k l hkl _ _ ↦ h k l hkl, fun h k l hkl ↦ ?_⟩
  by_cases hr : r k = ∅; · rw [hr]; exact Or.inr (Or.inl (areSeparated_empty_left _))
  by_cases hs : s l = ∅; · rw [hs]; exact Or.inr (Or.inl (areSeparated_empty_right _))
  exact h k l hkl hr hs

/-- Right additivity of `seqPrec` over support-orthogonal sequences. -/
theorem seqPrec_seqAdd_right_iff {N : ℕ} {base r s₁ s₂ : Fin N → Set Plane}
    (hs : SeqOrthogonal s₁ s₂) :
    seqPrec base r (seqAdd s₁ s₂) ↔ seqPrec base r s₁ ∧ seqPrec base r s₂ := by
  rw [seqPrec_iff_nonempty, seqPrec_iff_nonempty, seqPrec_iff_nonempty]; constructor
  · intro h; refine ⟨fun k l hkl hr hs1 ↦ ?_, fun k l hkl hr hs2 ↦ ?_⟩
    · have hsum : seqAdd s₁ s₂ l = s₁ l := by
        rw [seqAdd_apply, (seqOrthogonal_iff.mp hs l).resolve_left hs1, Set.union_empty]
      simpa only [hsum] using h k l hkl hr (by rwa [hsum])
    · have hsum : seqAdd s₁ s₂ l = s₂ l := by
        rw [seqAdd_apply, (seqOrthogonal_iff.mp hs l).resolve_right hs2, Set.empty_union]
      simpa only [hsum] using h k l hkl hr (by rwa [hsum])
  · rintro ⟨h1, h2⟩ k l hkl hr hsum
    rcases seqOrthogonal_iff.mp hs l with hs1 | hs2
    · have heq : seqAdd s₁ s₂ l = s₂ l := by rw [seqAdd_apply, hs1, Set.empty_union]
      rw [heq] at hsum ⊢; exact h2 k l hkl hr hsum
    · have heq : seqAdd s₁ s₂ l = s₁ l := by rw [seqAdd_apply, hs2, Set.union_empty]
      rw [heq] at hsum ⊢; exact h1 k l hkl hr hsum

/-- Left additivity of `seqPrec` over support-orthogonal sequences. -/
theorem seqPrec_seqAdd_left_iff {N : ℕ} {base r₁ r₂ s : Fin N → Set Plane}
    (hr : SeqOrthogonal r₁ r₂) :
    seqPrec base (seqAdd r₁ r₂) s ↔ seqPrec base r₁ s ∧ seqPrec base r₂ s := by
  rw [seqPrec_iff_nonempty, seqPrec_iff_nonempty, seqPrec_iff_nonempty]; constructor
  · intro h; refine ⟨fun k l hkl hr1 hs ↦ ?_, fun k l hkl hr2 hs ↦ ?_⟩
    · have hsum : seqAdd r₁ r₂ k = r₁ k := by
        rw [seqAdd_apply, (seqOrthogonal_iff.mp hr k).resolve_left hr1, Set.union_empty]
      simpa only [hsum] using h k l hkl (by rwa [hsum]) hs
    · have hsum : seqAdd r₁ r₂ k = r₂ k := by
        rw [seqAdd_apply, (seqOrthogonal_iff.mp hr k).resolve_right hr2, Set.empty_union]
      simpa only [hsum] using h k l hkl (by rwa [hsum]) hs
  · rintro ⟨h1, h2⟩ k l hkl hsum hs
    rcases seqOrthogonal_iff.mp hr k with hr1 | hr2
    · have heq : seqAdd r₁ r₂ k = r₂ k := by rw [seqAdd_apply, hr1, Set.empty_union]
      rw [heq] at hsum ⊢; exact h2 k l hkl hsum hs
    · have heq : seqAdd r₁ r₂ k = r₁ k := by rw [seqAdd_apply, hr2, Set.union_empty]
      rw [heq] at hsum ⊢; exact h1 k l hkl hsum hs

/-- Additivity rule for `seqPrec` over support-orthogonal decompositions. -/
theorem seqPrec_rule_F {N : ℕ} {base r₁ r₂ s₁ s₂ : Fin N → Set Plane}
    (hr : SeqOrthogonal r₁ r₂) (hs : SeqOrthogonal s₁ s₂) :
    (seqPrec base (seqAdd r₁ r₂) (seqAdd s₁ s₂) ↔
      seqPrec base (seqAdd r₁ r₂) s₁ ∧ seqPrec base (seqAdd r₁ r₂) s₂) ∧
    (seqPrec base (seqAdd r₁ r₂) (seqAdd s₁ s₂) ↔
      seqPrec base r₁ (seqAdd s₁ s₂) ∧ seqPrec base r₂ (seqAdd s₁ s₂)) :=
  ⟨seqPrec_seqAdd_right_iff hs, seqPrec_seqAdd_left_iff hr⟩

private theorem seqBigAdd_eq_of_orth {I_len N : ℕ} {r : Fin I_len → Fin N → Set Plane}
    (hr : ∀ I₁ I₂ : Fin I_len, I₁ ≠ I₂ → SeqOrthogonal (r I₁) (r I₂))
    {I : Fin I_len} {k : Fin N} (hrI : r I k ≠ ∅) : seqBigAdd r k = r I k := by
  ext x; simp only [seqBigAdd_apply, Set.mem_iUnion]
  refine ⟨fun ⟨I', hx⟩ ↦ ?_, fun hx ↦ ⟨I, hx⟩⟩
  by_cases hII' : I' = I; · rwa [hII'] at hx
  have hemp := (seqOrthogonal_iff.mp (hr I' I hII') k).resolve_right hrI
  rw [hemp] at hx; exact False.elim hx

/-- Iterated additivity of `seqPrec` over pairwise support-orthogonal indexed families. -/
theorem seqPrec_seqBigAdd_iff {I_len J_len N : ℕ} {base : Fin N → Set Plane}
    {r : Fin I_len → Fin N → Set Plane} {s : Fin J_len → Fin N → Set Plane}
    (hr : ∀ I₁ I₂ : Fin I_len, I₁ ≠ I₂ → SeqOrthogonal (r I₁) (r I₂))
    (hs : ∀ J₁ J₂ : Fin J_len, J₁ ≠ J₂ → SeqOrthogonal (s J₁) (s J₂)) :
    seqPrec base (seqBigAdd r) (seqBigAdd s) ↔ ∀ (I : Fin I_len) (J : Fin J_len),
      seqPrec base (r I) (s J) := by
  rw [seqPrec_iff_nonempty]; constructor
  · intro h I J; rw [seqPrec_iff_nonempty]; intro k l hkl hrI hsJ
    have hbr := seqBigAdd_eq_of_orth hr hrI; have hbs := seqBigAdd_eq_of_orth hs hsJ
    simpa only [hbr, hbs] using h k l hkl (by rwa [hbr]) (by rwa [hbs])
  · intro h k l hkl hne_r hne_s
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne_r
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne_s
    rw [seqBigAdd_apply, Set.mem_iUnion] at hx hy
    obtain ⟨I, hxI⟩ := hx; obtain ⟨J, hyJ⟩ := hy
    have hrI : r I k ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hxI⟩
    have hsJ : s J l ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨y, hyJ⟩
    rw [seqBigAdd_eq_of_orth hr hrI, seqBigAdd_eq_of_orth hs hsJ]
    exact seqPrec_iff_nonempty.mp (h I J) k l hkl hrI hsJ

/-- Ordering rule: if `s < r`, then `r ≺_{base} s`. -/
theorem seqPrec_rule_G {N : ℕ} (base : Fin N → Set Plane) {r s : Fin N → Set Plane}
    (hsr : SeqBefore s r) : seqPrec base r s :=
  seqPrec_iff_nonempty.mpr fun k l hkl hr hs ↦
    False.elim (lt_asymm hkl ((seqBefore_iff.mp hsr) l k hs hr))

/-- Separability rule: if `⋃ r` and `⋃ s` are separated, then `r ≺_{base} s`. -/
theorem seqPrec_rule_H {N : ℕ} (base : Fin N → Set Plane) {r s : Fin N → Set Plane}
    (hsep : AreSeparated (seqFullUnion r) (seqFullUnion s)) : seqPrec base r s :=
  seqPrec_iff.mpr fun k l _ ↦ Or.inr (Or.inl (hsep.mono
    (fun _ hx ↦ mem_seqFullUnion_iff.mpr ⟨k, hx⟩) (fun _ hx ↦ mem_seqFullUnion_iff.mpr ⟨l, hx⟩)))

/-- Containing rule: if `r` is supported in block `K`, `s` is supported in block `L` with
`K + 2 ≤ L`, and either `⋃ r` or `⋃ s` lies in the intermediate union `t([K + 1, L - 1])`,
then `r ≺_{t^A} s`. -/
theorem seqPrec_rule_I {τ : Set (Set Plane × Set Plane)} {M m' : ℕ} (hm' : 0 < m')
    {t' : (Set Plane × Set Plane) → Fin m' → Set Plane} (hfill : IsFilling τ t')
    {t t₁ : Fin M → Set Plane} (hτ : ∀ P : Fin M, (t P, t₁ P) ∈ τ)
    {r s : Fin (M * m') → Set Plane} {K L : Fin M}
    (hrK : ∀ idx : Fin (M * m'), idx.val / m' ≠ K.val → r idx = ∅)
    (hsL : ∀ idx : Fin (M * m'), idx.val / m' ≠ L.val → s idx = ∅)
    (hKL : K.val + 2 ≤ L.val)
    (hsub : seqFullUnion r ⊆ seqUnion t ⟨K.val + 1, by omega⟩ ⟨L.val - 1, by omega⟩ ∨
      seqFullUnion s ⊆ seqUnion t ⟨K.val + 1, by omega⟩ ⟨L.val - 1, by omega⟩) :
    seqPrec (antiOrder (fun P ↦ t' (t P, t₁ P))) r s := by
  refine seqPrec_iff_nonempty.mpr fun idx₁ idx₂ _ hr1 hs2 ↦ ?_
  have hdiv1 : idx₁.val / m' = K.val := by by_contra hne; exact hr1 (hrK idx₁ hne)
  have hdiv2 : idx₂.val / m' = L.val := by by_contra hne; exact hs2 (hsL idx₂ hne)
  have hidx1_lt : idx₁.val < (K.val + 1) * m' := by
    rw [← hdiv1, Nat.succ_mul, Nat.mul_comm (idx₁.val / m') m']
    have := Nat.div_add_mod idx₁.val m'; have := Nat.mod_lt idx₁.val hm'; omega
  have hidx2_ge : L.val * m' ≤ idx₂.val := hdiv2 ▸ Nat.div_mul_le_self idx₂.val m'
  have hgap : idx₁.val + 2 ≤ idx₂.val := by
    have hmul : (K.val + 2) * m' ≤ L.val * m' := Nat.mul_le_mul_right m' hKL
    have : (K.val + 2) * m' = (K.val + 1) * m' + m' := by ring
    omega
  rw [iUnion_Ioo_eq_seqUnion _ hgap]
  let tA := antiOrder (fun P ↦ t' (t P, t₁ P))
  have hmid_sub : seqUnion t ⟨K.val + 1, by omega⟩ ⟨L.val - 1, by omega⟩ ⊆
      seqUnion tA ⟨idx₁.val + 1, by omega⟩ ⟨idx₂.val - 1, by omega⟩ := by
    intro x hx; obtain ⟨P, hP_lo, hP_hi, hxP⟩ := mem_seqUnion_iff.mp hx
    rw [← antiOrder_seqUnion_block hm' hfill hτ P, mem_seqUnion_iff] at hxP
    obtain ⟨j, hj_lo, hj_hi, hxj⟩ := hxP
    have hP1 : K.val + 1 ≤ P.val := Fin.le_def.mp hP_lo
    have hP2 : P.val ≤ L.val - 1 := Fin.le_def.mp hP_hi
    have hj1 : P.val * m' ≤ j.val := Fin.le_def.mp hj_lo
    have hj2 : j.val ≤ (P.val + 1) * m' - 1 := Fin.le_def.mp hj_hi
    have hmul_lo : (K.val + 1) * m' ≤ P.val * m' := Nat.mul_le_mul_right m' hP1
    have hmul_hi : (P.val + 1) * m' ≤ L.val * m' := Nat.mul_le_mul_right m' (by omega)
    have hpos : 0 < (P.val + 1) * m' := Nat.mul_pos (Nat.succ_pos P.val) hm'
    exact mem_seqUnion_iff.mpr
      ⟨j, Fin.le_def.mpr (by dsimp only; omega), Fin.le_def.mpr (by dsimp only; omega), hxj⟩
  rcases hsub with hr_sub | hs_sub
  · exact Or.inr (Or.inr (Or.inl fun _ hx ↦
      hmid_sub (hr_sub (mem_seqFullUnion_iff.mpr ⟨idx₁, hx⟩))))
  · exact Or.inr (Or.inr (Or.inr fun _ hx ↦
      hmid_sub (hs_sub (mem_seqFullUnion_iff.mpr ⟨idx₂, hx⟩))))

/-- Positive block embedding preserves `seqPrec` relative to the embedded base sequence. -/
theorem seqPrec_blockEmbedPos_iff {M m' : ℕ} (K : Fin M) (n p q : Fin m' → Set Plane) :
    seqPrec (blockEmbedPos K n) (blockEmbedPos K p) (blockEmbedPos K q) ↔ seqPrec n p q := by
  rw [seqPrec_iff_nonempty, seqPrec_iff_nonempty]; constructor
  · intro h k₁ k₂ hk hp1 hq2
    let idx₁ : Fin (M * m') := ⟨K.val * m' + k₁.val, mul_add_lt_mul K k₁⟩
    let idx₂ : Fin (M * m') := ⟨K.val * m' + k₂.val, mul_add_lt_mul K k₂⟩
    have h1 := blockEmbedPos_apply_self K p k₁; have h2 := blockEmbedPos_apply_self K q k₂
    have hres := h idx₁ idx₂
      (Fin.lt_def.mpr (by dsimp only [idx₁, idx₂]; have := Fin.lt_def.mp hk; omega))
      (h1 ▸ hp1) (h2 ▸ hq2)
    rw [h1, h2] at hres
    have hunion : (⋃ idx ∈ Finset.Ioo idx₁ idx₂, blockEmbedPos K n idx) ⊆
        (⋃ k ∈ Finset.Ioo k₁ k₂, n k) := by
      intro x hx; simp only [Set.mem_iUnion, Finset.mem_Ioo, Fin.lt_def] at hx ⊢
      obtain ⟨idx, ⟨hlo, hhi⟩, hx_idx⟩ := hx; dsimp only [idx₁, idx₂] at hlo hhi
      obtain ⟨k, hidx_eq⟩ := exists_block_idx (M := M) (m' := m') (idx := idx) K
        ⟨by omega, by rw [Nat.succ_mul]; have := k₂.isLt; omega⟩
      rw [hidx_eq, blockEmbedPos_apply_self] at hx_idx; rw [hidx_eq] at hlo hhi
      dsimp only at hlo hhi; exact ⟨k, ⟨by omega, by omega⟩, hx_idx⟩
    exact hres.imp_right (Or.imp_right (Or.imp (·.trans hunion) (·.trans hunion)))
  · intro h idx₁ idx₂ hlt hp1 hq2
    obtain ⟨k₁, hidx1⟩ := exists_block_idx K (blockEmbedPos_mem_bounds hp1)
    obtain ⟨k₂, hidx2⟩ := exists_block_idx K (blockEmbedPos_mem_bounds hq2)
    have hunion : (⋃ k ∈ Finset.Ioo k₁ k₂, n k) ⊆
        (⋃ idx ∈ Finset.Ioo idx₁ idx₂, blockEmbedPos K n idx) := by
      intro x hx; simp only [Set.mem_iUnion, Finset.mem_Ioo, Fin.lt_def] at hx ⊢
      obtain ⟨k, ⟨hlo, hhi⟩, hxk⟩ := hx
      let idx : Fin (M * m') := ⟨K.val * m' + k.val, mul_add_lt_mul K k⟩
      refine ⟨idx, ⟨by rw [hidx1]; dsimp only [idx]; omega,
        by rw [hidx2]; dsimp only [idx]; omega⟩, ?_⟩
      dsimp only [idx]; rwa [blockEmbedPos_apply_self]
    have hp1' : p k₁ ≠ ∅ := by rwa [hidx1, blockEmbedPos_apply_self] at hp1
    have hq2' : q k₂ ≠ ∅ := by rwa [hidx2, blockEmbedPos_apply_self] at hq2
    have hlt_val := Fin.lt_def.mp hlt; rw [hidx1, hidx2] at hlt_val; dsimp only at hlt_val
    have hres := (h k₁ k₂ (Fin.lt_def.mpr (by omega)) hp1' hq2').imp_right
      (Or.imp_right (Or.imp (·.trans hunion) (·.trans hunion)))
    have heq1 : blockEmbedPos K p idx₁ = p k₁ := by rw [hidx1, blockEmbedPos_apply_self]
    have heq2 : blockEmbedPos K q idx₂ = q k₂ := by rw [hidx2, blockEmbedPos_apply_self]
    rwa [heq1, heq2]

/-- Sequence inversion reverses the order of `seqPrec`. -/
theorem seqPrec_seqRev_iff {m' : ℕ} (n p q : Fin m' → Set Plane) :
    seqPrec (seqRev n) (seqRev q) (seqRev p) ↔ seqPrec n p q := by
  have himp : ∀ (a b c : Fin m' → Set Plane),
      seqPrec a b c → seqPrec (seqRev a) (seqRev c) (seqRev b) := by
    intro a b c h; refine seqPrec_iff.mpr fun k₁ k₂ hlt ↦ ?_
    have hk_lt : k₂.rev < k₁.rev := Fin.lt_def.mpr (by
      simp only [Fin.val_rev]; have := Fin.lt_def.mp hlt; have := k₁.isLt; have := k₂.isLt; omega)
    have hres := (seqPrec_iff.mp h) k₂.rev k₁.rev hk_lt; simp only [seqRev_apply]
    have hunion : (⋃ i ∈ Finset.Ioo k₂.rev k₁.rev, a i) = (⋃ j ∈ Finset.Ioo k₁ k₂, a j.rev) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_Ioo, Fin.lt_def]; constructor
      · rintro ⟨i, ⟨h1, h2⟩, hxi⟩
        refine ⟨i.rev, ⟨?_, ?_⟩, by simpa using hxi⟩ <;>
          (simp only [Fin.val_rev] at h1 h2 ⊢; have := k₁.isLt; have := k₂.isLt
           have := i.isLt; omega)
      · rintro ⟨j, ⟨h1, h2⟩, hxj⟩
        refine ⟨j.rev, ⟨?_, ?_⟩, hxj⟩ <;>
          (simp only [Fin.val_rev]; have := k₁.isLt; have := k₂.isLt; have := j.isLt; omega)
    rw [hunion] at hres
    exact hres.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl h.symm))
        (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inr h))) (fun h ↦ Or.inr (Or.inr (Or.inl h)))))
  refine ⟨fun h ↦ ?_, himp n p q⟩
  have h' := himp (seqRev n) (seqRev q) (seqRev p) h
  rwa [seqRev_seqRev, seqRev_seqRev, seqRev_seqRev] at h'

/-- Negative block embedding reverses `seqPrec` relative to the embedded base sequence. -/
theorem seqPrec_blockEmbedNeg_iff {M m' : ℕ} (K : Fin M) (n p q : Fin m' → Set Plane) :
    seqPrec (blockEmbedNeg K n) (blockEmbedNeg K q) (blockEmbedNeg K p) ↔ seqPrec n p q := by
  rw [blockEmbedNeg_def, blockEmbedNeg_def, blockEmbedNeg_def]
  exact (seqPrec_blockEmbedPos_iff K (seqRev n) (seqRev q) (seqRev p)).trans
    (seqPrec_seqRev_iff n p q)

/-- Shifting rule for even blocks (`K.val % 2 = 0`): `p ≺_{a K} q` implies
`p ↗_1^K ≺_{antiOrder a} q ↗_1^K`. -/
theorem seqPrec_rule_J_pos {M m' : ℕ} {a : Fin M → Fin m' → Set Plane} {K : Fin M}
    (hK : K.val % 2 = 0) {p q : Fin m' → Set Plane} (hpq : seqPrec (a K) p q) :
    seqPrec (antiOrder a) (blockEmbedPos K p) (blockEmbedPos K q) := by
  refine ((seqPrec_blockEmbedPos_iff K (a K) p q).mpr hpq).mono_base fun idx ↦ ?_
  by_cases h_in : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m'
  · obtain ⟨k, hidx⟩ := exists_block_idx K h_in
    rw [hidx, blockEmbedPos_apply_self, antiOrder_block_apply,
      seqRevIter_of_even (Nat.even_iff.mpr hK)]
  · rw [blockEmbedPos_eq_empty_of_not_in_block K (a K) h_in]; exact Set.empty_subset _

/-- Shifting rule for odd blocks (`K.val % 2 = 1`): `p ≺_{a K} q` implies
`q ↗_{-1}^K ≺_{antiOrder a} p ↗_{-1}^K`. -/
theorem seqPrec_rule_J_neg {M m' : ℕ} {a : Fin M → Fin m' → Set Plane} {K : Fin M}
    (hK : K.val % 2 = 1) {p q : Fin m' → Set Plane} (hpq : seqPrec (a K) p q) :
    seqPrec (antiOrder a) (blockEmbedNeg K q) (blockEmbedNeg K p) := by
  refine ((seqPrec_blockEmbedNeg_iff K (a K) p q).mpr hpq).mono_base fun idx ↦ ?_
  by_cases h_in : K.val * m' ≤ idx.val ∧ idx.val < (K.val + 1) * m'
  · obtain ⟨k, hidx⟩ := exists_block_idx K h_in
    rw [hidx, blockEmbedNeg_apply_self, antiOrder_block_apply,
      seqRevIter_of_odd (Nat.odd_iff.mpr hK), seqRev_apply]
  · rw [blockEmbedNeg_eq_empty_of_not_in_block K _ h_in]; exact Set.empty_subset _

end Papers.arxiv_2407_03016
