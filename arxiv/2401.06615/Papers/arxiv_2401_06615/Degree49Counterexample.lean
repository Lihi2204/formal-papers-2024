module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06615.Defs

/-!
# Degree-49 Counterexample for $\mathcal{A}//\mathcal{A}_2$

Combinatorial enumeration of $2$-admissible multi-indices of fixed degree and the degree-$49$
counterexample showing that the naive Davis–Wilson basis predicate fails for
$\mathcal{A}//\mathcal{A}_2$: no candidate basis element exists in degree $49$, yet
$\mathrm{Sq}^{49} \neq 0$ in $\mathcal{A}//\mathcal{A}_2$.

## Main declarations

- **Admissible enumeration**: `admDegList`, `admDegList_def`, `admDegList_zero`,
  `admDegList_succ`, `mem_admDegList_iff`, `no_naive_a2_basis_deg49`.
- **Degree-49 functional & counterexample**: `f49`, `f49_def`, `f49_apply`,
  `f49_steenrodSqGen_49`, `f49_steenrodWord_eq_zero_of_admissible`,
  `f49_eq_zero_of_mem_steenrodDegSubmodule`, `f49_mul_two_pow_eq_zero`,
  `f49_eq_zero_of_mem_leftAugIdeal`, `a2Quot_deg49_ne_zero`, `naive_a2_basis_false_at_deg49`.

## Source correspondence

`final.tex:398-406` (`arXiv:2401.06615`, NYJM 30 (2024), 513–520):
- Paragraph on $\mathcal{A}//\mathcal{A}_n$ and degree $49$ (`final.tex:398-406`):
  `no_naive_a2_basis_deg49`, `a2Quot_deg49_ne_zero`, `naive_a2_basis_false_at_deg49`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06615

open AlgebraicTopology PaperLib.AlgebraicTopology

/-! ### Part 1: Computable Enumeration of Admissible Multi-Indices by Degree -/

private def admDegListFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | fuel + 1, bound, d + 1 =>
    ((List.range (min bound (d + 1) - d / 2)).map (· + (d / 2 + 1))).flatMap fun a ↦
      (admDegListFuel fuel (a / 2) (d + 1 - a)).map (a :: ·)

/-- Computable list of all $2$-admissible multi-indices of total degree `deg` whose initial entry
(if nonempty) is at most `bound`. -/
def admDegList (bound deg : ℕ) : List (List ℕ) :=
  admDegListFuel deg bound deg

private lemma admDegListFuel_eq_of_le :
    ∀ (f₁ f₂ bound deg : ℕ), deg ≤ f₁ → deg ≤ f₂ →
      admDegListFuel f₁ bound deg = admDegListFuel f₂ bound deg
  | _, _, _, 0, _, _ => by cases ‹ℕ› <;> simp [admDegListFuel]
  | 0, _, _, _ + 1, h1, _ => by omega
  | _ + 1, 0, _, _ + 1, _, h2 => by omega
  | f₁ + 1, f₂ + 1, bound, d + 1, _, _ => by
    simp only [admDegListFuel]
    refine List.flatMap_congr fun a ha ↦ ?_
    simp only [List.mem_map, List.mem_range] at ha; obtain ⟨k, _, rfl⟩ := ha
    congr 1; exact admDegListFuel_eq_of_le f₁ f₂ _ _ (by omega) (by omega)

/-- `admDegList bound 0` is `[[]]`. -/
@[simp, grind =]
theorem admDegList_zero (bound : ℕ) : admDegList bound 0 = [[]] := by rw [admDegList]; rfl

/-- Step recursion for `admDegList bound (deg + 1)`. -/
theorem admDegList_succ (bound deg : ℕ) :
    admDegList bound (deg + 1) =
      ((List.range (min bound (deg + 1) - deg / 2)).map (· + (deg / 2 + 1))).flatMap fun a ↦
        (admDegList (a / 2) (deg + 1 - a)).map (a :: ·) := by
  simp only [admDegList, admDegListFuel]
  refine List.flatMap_congr fun a ha ↦ ?_
  simp only [List.mem_map, List.mem_range] at ha; obtain ⟨k, _, rfl⟩ := ha
  congr 1; exact admDegListFuel_eq_of_le deg _ _ _ (by omega) le_rfl

/-- Definitional equation for `admDegList`. -/
lemma admDegList_def (bound deg : ℕ) :
    admDegList bound deg = match deg with
      | 0 => [[]]
      | d + 1 =>
        ((List.range (min bound (d + 1) - d / 2)).map (· + (d / 2 + 1))).flatMap fun a ↦
          (admDegList (a / 2) (d + 1 - a)).map (a :: ·) := by
  cases deg <;> [exact admDegList_zero bound; exact admDegList_succ bound _]

private lemma deg_lt_of_adm_head {a : ℕ} {L : List ℕ}
    (hL : IsAdmissibleMultiIndex 2 L) (ha : 0 < a) (hhead : ∀ x ∈ L.head?, 2 * x ≤ a) :
    multiIndexDegree L < a := by
  induction L generalizing a with
  | nil => simpa using ha
  | cons b L' ih =>
    have hb := ((isAdmissibleMultiIndex_iff 2 (b :: L')).mp hL).1 b List.mem_cons_self
    have hba := hhead b rfl
    cases L' with
    | nil => simp [multiIndexDegree_cons]; omega
    | cons c L'' =>
      have hcc := (isAdmissibleMultiIndex_cons_cons_iff 2 b c L'').mp hL
      have := ih hcc.2.2.2 hb fun x hx ↦ by
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx; exact hcc.2.2.1
      rw [multiIndexDegree_cons]; omega

private lemma mem_admDegListFuel_iff :
    ∀ (fuel bound deg : ℕ), deg ≤ fuel → ∀ (L : List ℕ),
      L ∈ admDegListFuel fuel bound deg ↔
        IsAdmissibleMultiIndex 2 L ∧ multiIndexDegree L = deg ∧ ∀ i ∈ L.head?, i ≤ bound
  | _, bound, 0, _, L => by
    cases ‹ℕ› <;> simp only [admDegListFuel, List.mem_singleton]
    all_goals
      refine ⟨fun h ↦ by subst h; simp [isAdmissibleMultiIndex_nil], fun ⟨hL, hdeg, _⟩ ↦ ?_⟩
      cases L with
      | nil => rfl
      | cons a L' =>
        have := ((isAdmissibleMultiIndex_iff 2 (a :: L')).mp hL).1 a List.mem_cons_self
        rw [multiIndexDegree_cons] at hdeg; omega
  | 0, _, _ + 1, hfd, _ => by omega
  | fuel + 1, bound, d + 1, hfd, L => by
    simp only [admDegListFuel, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨a, ⟨k, hk, hka⟩, L', hL', rfl⟩; subst hka
      obtain ⟨hAdmL', hdegL', hheadL'⟩ :=
        (mem_admDegListFuel_iff fuel _ _ (by omega) L').mp hL'
      refine ⟨?_, by rw [multiIndexDegree_cons, hdegL']; omega, fun i hi ↦ ?_⟩
      · cases L' with
        | nil =>
          exact (isAdmissibleMultiIndex_singleton_iff 2 _).mpr ⟨by omega, isAdmissibleMod_two _⟩
        | cons b L'' =>
          have hb := hheadL' b rfl
          exact (isAdmissibleMultiIndex_cons_cons_iff 2 _ b L'').mpr
            ⟨by omega, isAdmissibleMod_two _, by rw [isAdmissibleStep_iff]; omega, hAdmL'⟩
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hi; omega
    · rintro ⟨hAdm, hdeg, hhead⟩
      cases L with
      | nil => simp at hdeg
      | cons a L' =>
        have ha_pos := ((isAdmissibleMultiIndex_iff 2 (a :: L')).mp hAdm).1 a List.mem_cons_self
        have ha_bound := hhead a rfl
        have ⟨htail, hhead'⟩ : IsAdmissibleMultiIndex 2 L' ∧ ∀ x ∈ L'.head?, x ≤ a / 2 := by
          cases L' with
          | nil => exact ⟨isAdmissibleMultiIndex_nil 2, fun x hx ↦ by simp at hx⟩
          | cons b L'' =>
            have hcc := (isAdmissibleMultiIndex_cons_cons_iff 2 a b L'').mp hAdm
            refine ⟨hcc.2.2.2, fun x hx ↦ ?_⟩
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            have hstep := hcc.2.2.1; rw [isAdmissibleStep_iff] at hstep; omega
        have hlt := deg_lt_of_adm_head htail ha_pos fun x hx ↦ by have := hhead' x hx; omega
        rw [multiIndexDegree_cons] at hdeg
        refine ⟨a, ⟨a - (d / 2 + 1), by omega, by omega⟩, L', ?_, rfl⟩
        exact (mem_admDegListFuel_iff fuel _ _ (by omega) L').mpr ⟨htail, by omega, hhead'⟩

/-- Membership characterization for `admDegList`: `L ∈ admDegList bound deg` iff `L` is
$2$-admissible of total degree `deg` with initial entry at most `bound`. -/
@[simp, grind =]
theorem mem_admDegList_iff {bound deg : ℕ} {L : List ℕ} :
    L ∈ admDegList bound deg ↔
      IsAdmissibleMultiIndex 2 L ∧ multiIndexDegree L = deg ∧ ∀ i ∈ L.head?, i ≤ bound :=
  mem_admDegListFuel_iff deg bound deg le_rfl L

private def fastPopFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 2 + fastPopFuel f (n / 2)

private lemma fastPopFuel_eq_popcount : ∀ f n : ℕ, n < 2 ^ f → fastPopFuel f n = n.popcount
  | 0, n, hn => by
    obtain rfl : n = 0 := by omega
    rw [fastPopFuel, Nat.popcount_zero]
  | f + 1, n, hn => by
    rw [fastPopFuel]; split_ifs with h0
    · subst h0; simp
    · have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      have ih := fastPopFuel_eq_popcount f (n / 2) (by omega)
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · rw [hm, ih, zero_add]; conv_rhs => rw [hdiv, hm, add_zero, Nat.popcount_two_mul]
      · rw [hm, ih, add_comm]; conv_rhs => rw [hdiv, hm, Nat.popcount_two_mul_add_one]

private def noNaiveA2List (ls : List (List ℕ)) : Bool :=
  ls.all fun L ↦ match L.getLast? with
    | none => true | some i => decide (i < 8) || L.any fun x ↦ decide (fastPopFuel 6 (x - 1) < 3)

private lemma admDegList_49_no_naive_bool : noNaiveA2List (admDegList 49 49) = true := by decide

/-- No admissible multi-index of degree $49$ satisfies the naive $\mathcal{A}//\mathcal{A}_2$
basis condition ($i_k \ge 8$ and $\alpha(i_s - 1) \ge 3$ for all entries). -/
theorem no_naive_a2_basis_deg49 :
    ¬ ∃ I : AdmissibleSqIndex,
      multiIndexDegree I.1 = 49 ∧ (∀ i ∈ I.1.getLast?, 8 ≤ i) ∧
        (∀ i ∈ I.1, 3 ≤ (i - 1).popcount) := by
  rintro ⟨I, hdeg, hlast, hpop⟩
  have hb := List.all_eq_true.mp admDegList_49_no_naive_bool I.1 (mem_admDegList_iff.mpr
    ⟨I.2, hdeg, fun i hi ↦ by
      have h := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) i (List.mem_of_head? hi)
      rw [← multiIndexDegree_def, hdeg] at h; exact h⟩)
  cases hgl : I.1.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at hgl; simp [hgl] at hdeg
  | some i =>
    rw [hgl] at hb; simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hb
    rcases hb with hi | ⟨x, hx, _⟩
    · have := hlast i (by rw [hgl]; rfl); omega
    · have hle := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
      rw [← multiIndexDegree_def, hdeg] at hle
      have := hpop x hx; rw [← fastPopFuel_eq_popcount 6 (x - 1) (by omega)] at this; omega

/-! ### Part 2: Degree-49 Functional and Nonvanishing in $\mathcal{A}//\mathcal{A}_2$ -/

/-- $\mathbb{Z}/2\mathbb{Z}$-linear functional $f_{49} : \mathcal{A} \to \mathbb{Z}/2\mathbb{Z}$
supported on $\mathrm{Sq}^{49}$, $\mathrm{Sq}^{37}\mathrm{Sq}^{12}$, and
$\mathrm{Sq}^{34}\mathrm{Sq}^{15}$. -/
noncomputable def f49 : ModTwoSteenrodAlgebra →ₗ[ZMod 2] ZMod 2 :=
  serreCartanBasis.constr (ZMod 2) fun I ↦
    if I.1 = [49] ∨ I.1 = [37, 12] ∨ I.1 = [34, 15] then 1 else 0

/-- Definitional equation for `f49`. -/
lemma f49_def :
    f49 = serreCartanBasis.constr (ZMod 2) fun I ↦
      if I.1 = [49] ∨ I.1 = [37, 12] ∨ I.1 = [34, 15] then 1 else 0 := by rw [f49]

/-- Evaluation of `f49` on any Serre–Cartan basis word `steenrodWord I.1`. -/
@[simp]
theorem f49_apply (I : AdmissibleSqIndex) :
    f49 (steenrodWord I.1) =
      if I.1 = [49] ∨ I.1 = [37, 12] ∨ I.1 = [34, 15] then 1 else 0 := by
  rw [f49_def, ← serreCartanBasis_apply I, Module.Basis.constr_basis]

/-- `f49 (steenrodSqGen 49) = 1`. -/
@[simp]
theorem f49_steenrodSqGen_49 : f49 (steenrodSqGen 49) = 1 := by
  have hAdm := (isAdmissibleMultiIndex_singleton_iff 2 49).mpr ⟨by omega, isAdmissibleMod_two 49⟩
  rw [← steenrodWord_singleton, f49_apply ⟨[49], hAdm⟩]; simp

/-- `f49` vanishes on all admissible words other than `[49]`, `[37, 12]`, and `[34, 15]`. -/
theorem f49_steenrodWord_eq_zero_of_admissible {L : List ℕ} (hL : IsAdmissibleMultiIndex 2 L)
    (hne : L ≠ [49] ∧ L ≠ [37, 12] ∧ L ≠ [34, 15]) : f49 (steenrodWord L) = 0 := by
  rw [f49_apply ⟨L, hL⟩]; simp [hne.1, hne.2.1, hne.2.2]

/-- `f49` vanishes on every homogeneous component `steenrodDegSubmodule d` with `d ≠ 49`. -/
theorem f49_eq_zero_of_mem_steenrodDegSubmodule {d : ℕ} (hd : d ≠ 49)
    {θ : ModTwoSteenrodAlgebra} (hθ : θ ∈ steenrodDegSubmodule d) : f49 θ = 0 := by
  have hrepr : (serreCartanBasis.repr θ).sum (fun I c ↦ c • steenrodWord I.1) = θ := by
    simpa only [Finsupp.linearCombination_apply, serreCartanBasis_apply] using
      serreCartanBasis.linearCombination_repr θ
  rw [← hrepr, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  have hdeg := mem_steenrodDegSubmodule_iff.mp hθ I (Finsupp.mem_support_iff.mp hI)
  have hne : I.1 ≠ [49] ∧ I.1 ≠ [37, 12] ∧ I.1 ≠ [34, 15] := by
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> rw [heq] at hdeg <;> simp at hdeg <;> exact hd hdeg.symm
  rw [map_smul, f49_steenrodWord_eq_zero_of_admissible I.2 hne, smul_zero]

/-! ### Part 3: Computable Evaluator and Annihilation of $\mathcal{A}\overline{\mathcal{A}_2}$ -/

private def muStar : List ℕ → ℕ
  | [] => 0
  | _ :: L => muStar L + L.sum

private lemma muStar_append_rewritten_lt (A B : List ℕ) {a b c : ℕ}
    (hcb : c < b) (hsum : (a + b - c) + c = a + b) :
    muStar (A ++ [a + b - c, c] ++ B) < muStar (A ++ [a, b] ++ B) := by
  induction A with
  | nil => simp only [List.nil_append, List.cons_append, muStar, List.sum_cons]; omega
  | cons _ _ ih =>
    simp only [List.cons_append, List.append_assoc, muStar, List.sum_append, List.sum_cons,
      List.sum_nil] at ih ⊢; omega

private def findStep? : List ℕ → Option (List ℕ ⊕ (List ℕ × ℕ × ℕ × List ℕ))
  | [] => none
  | [0] => some (.inl [])
  | [_ + 1] => none
  | 0 :: b :: B => some (.inl (b :: B))
  | (n + 1) :: b :: B =>
    if n + 1 < 2 * b then some (.inr ([], n + 1, b, B))
    else match findStep? (b :: B) with
      | none => none
      | some (.inl L') => some (.inl ((n + 1) :: L'))
      | some (.inr (A, x, y, R)) => some (.inr ((n + 1) :: A, x, y, R))

private lemma findStep?_none : ∀ {w : List ℕ}, findStep? w = none → IsAdmissibleMultiIndex 2 w
  | [], _ => isAdmissibleMultiIndex_nil 2
  | [0], h => by simp [findStep?] at h
  | [n + 1], _ =>
    (isAdmissibleMultiIndex_singleton_iff 2 (n + 1)).mpr ⟨Nat.succ_pos n, isAdmissibleMod_two _⟩
  | 0 :: _ :: _, h => by simp [findStep?] at h
  | (n + 1) :: b :: B, h => by
    simp only [findStep?] at h; split_ifs at h with hlt
    cases hrec : findStep? (b :: B) with
    | none =>
      have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0; cases B <;> simp [findStep?] at hrec
      exact (isAdmissibleMultiIndex_cons_cons_iff 2 _ _ B).mpr
        ⟨Nat.succ_pos n, isAdmissibleMod_two _, by rw [isAdmissibleStep_iff]; omega,
          findStep?_none hrec⟩
    | some s => cases s <;> simp [hrec] at h

private lemma findStep?_inl :
    ∀ {w w' : List ℕ}, findStep? w = some (.inl w') →
      steenrodWord w = steenrodWord w' ∧ w'.length < w.length ∧
        w'.sum = w.sum ∧ muStar w' ≤ muStar w
  | [0], w', h => by
    simp only [findStep?, Option.some.injEq, Sum.inl.injEq] at h; subst h
    exact ⟨by rw [steenrodWord_cons, steenrodSqGen_zero, one_mul],
      Nat.lt_succ_self _, rfl, le_rfl⟩
  | 0 :: b :: B, w', h => by
    simp only [findStep?, Option.some.injEq, Sum.inl.injEq] at h; subst h
    exact ⟨by rw [steenrodWord_cons, steenrodSqGen_zero, one_mul],
      Nat.lt_succ_self _, by simp, by simp [muStar]⟩
  | (n + 1) :: b :: B, w', h => by
    simp only [findStep?] at h; split_ifs at h with hlt
    · simp at h
    · rcases hrec : findStep? (b :: B) with _ | (L' | _)
      · simp [hrec] at h
      · simp only [hrec, Option.some.injEq, Sum.inl.injEq] at h; subst h
        obtain ⟨hw, hlen, hsum, hmu⟩ := findStep?_inl hrec
        refine ⟨by rw [steenrodWord_cons (n + 1), hw, ← steenrodWord_cons],
          by simp only [List.length_cons] at hlen ⊢; omega, by simp [hsum], ?_⟩
        rw [muStar, muStar, hsum]; omega
      · simp [hrec] at h

private lemma findStep?_inr :
    ∀ {w A B : List ℕ} {a b : ℕ}, findStep? w = some (.inr (A, a, b, B)) →
      w = A ++ [a, b] ++ B ∧ 0 < a ∧ a < 2 * b
  | [0], _, _, _, _, h => by simp [findStep?] at h
  | 0 :: _ :: _, _, _, _, _, h => by simp [findStep?] at h
  | (n + 1) :: b :: R, A, B, x, y, h => by
    simp only [findStep?] at h; split_ifs at h with hlt
    · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, Nat.succ_pos n, hlt⟩
    · rcases hrec : findStep? (b :: R) with _ | (_ | p)
      · simp [hrec] at h
      · simp [hrec] at h
      · simp only [hrec, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        obtain ⟨hL, hx, hxy⟩ := findStep?_inr hrec; exact ⟨by simp [hL], hx, hxy⟩

private def isF49Target (w : List ℕ) : Bool :=
  w == [49] || w == [37, 12] || w == [34, 15]

private def f49WordAux : ℕ → List ℕ → Bool
  | 0, w => isF49Target w
  | k + 1, w =>
    match findStep? w with
    | none => isF49Target w
    | some (.inl w') => f49WordAux k w'
    | some (.inr (A, a, b, B)) =>
      (List.range (a / 2 + 1)).foldl (fun acc c ↦
        if (b - 1 - c).choose (a - 2 * c) % 2 == 1 then
          xor acc (f49WordAux k (A ++ [a + b - c, c] ++ B))
        else acc) false

private lemma boolToZMod2_foldl_range (n : ℕ) (p h : ℕ → Bool) (g : ℕ → ZMod 2)
    (hg : ∀ c < n, g c = if h c then 1 else 0) (init : Bool) :
    (if (List.range n).foldl (fun acc c ↦ if p c then xor acc (h c) else acc) init
        then (1 : ZMod 2) else 0) =
      (if init then 1 else 0) +
        ∑ c ∈ Finset.range n, (if p c then (1 : ZMod 2) else 0) * g c := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ← add_assoc, ← ih (fun c hc ↦ hg c (Nat.lt_succ_of_lt hc)),
      hg n (Nat.lt_succ_self n)]
    by_cases hpn : p n = true
    · simp only [hpn, ↓reduceIte, one_mul]
      cases ((List.range n).foldl
        (fun acc c ↦ if p c then xor acc (h c) else acc) init) <;> cases h n <;> decide
    · simp only [Bool.not_eq_true] at hpn; simp [hpn]

private lemma f49_steenrodWord_eq_f49WordAux :
    ∀ (k : ℕ) (w : List ℕ), w.length + muStar w ≤ k →
      f49 (steenrodWord w) = if f49WordAux k w then 1 else 0
  | 0, w, hk => by
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [f49WordAux, f49_apply ⟨[], isAdmissibleMultiIndex_nil 2⟩]; simp [isF49Target]
  | k + 1, w, hk => by
    rw [f49WordAux]
    rcases hstep : findStep? w with _ | s
    · rw [f49_apply ⟨w, findStep?_none hstep⟩]
      have ht : isF49Target w = true ↔ w = [49] ∨ w = [37, 12] ∨ w = [34, 15] := by
        simp [isF49Target, Bool.or_eq_true, beq_iff_eq, or_assoc]
      by_cases h : isF49Target w = true <;> [simp [h, ht.mp h];
        simp [h, show ¬ (w = [49] ∨ w = [37, 12] ∨ w = [34, 15]) from fun h' ↦ h (ht.mpr h')]]
    · cases s with
      | inl w' =>
        obtain ⟨hw, hlen, _, hmu⟩ := findStep?_inl hstep
        rw [hw]; exact f49_steenrodWord_eq_f49WordAux k w' (by omega)
      | inr p =>
        rcases p with ⟨A, a, b, B⟩; obtain ⟨rfl, ha, hab⟩ := findStep?_inr hstep
        have hword : steenrodWord (A ++ [a, b] ++ B) =
            ∑ c ∈ Finset.range (a / 2 + 1),
              ademCoeff a b c • steenrodWord (A ++ [a + b - c, c] ++ B) := by
          simp only [steenrodWord_append, steenrodWord_cons, steenrodWord_nil, mul_one,
            satisfiesAdemRelations_steenrodSqGen.adem ha hab, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← map_natCast (algebraMap (ZMod 2) ModTwoSteenrodAlgebra), ZMod.natCast_zmod_val,
            ← Algebra.smul_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
        rw [hword, map_sum]; simp only [map_smul, smul_eq_mul]
        have hIH : ∀ c < a / 2 + 1,
            f49 (steenrodWord (A ++ [a + b - c, c] ++ B)) =
              if f49WordAux k (A ++ [a + b - c, c] ++ B) then 1 else 0 := fun c hc ↦
          f49_steenrodWord_eq_f49WordAux k _ <| by
            have := muStar_append_rewritten_lt A B (a := a) (b := b) (c := c) (by omega) (by omega)
            simp only [List.length_append, List.length_cons, List.length_nil] at hk ⊢; omega
        rw [boolToZMod2_foldl_range (a / 2 + 1)
          (fun c ↦ (b - 1 - c).choose (a - 2 * c) % 2 == 1)
          (fun c ↦ f49WordAux k (A ++ [a + b - c, c] ++ B))
          (fun c ↦ f49 (steenrodWord (A ++ [a + b - c, c] ++ B))) hIH false]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [ademCoeff_def, ← ZMod.natCast_mod _ 2]
        rcases Nat.mod_two_eq_zero_or_one ((b - 1 - c).choose (a - 2 * c)) with hm | hm <;>
          simp [hm]

private lemma isAdmissible_append_of_le {L : List ℕ} (hL : IsAdmissibleMultiIndex 2 L)
    {a : ℕ} (ha : 0 < a) (hlast : ∀ p ∈ L.getLast?, 2 * a ≤ p) :
    IsAdmissibleMultiIndex 2 (L ++ [a]) := by
  have ⟨hpos, hchain, _⟩ := (isAdmissibleMultiIndex_iff 2 L).mp hL
  rw [isAdmissibleMultiIndex_iff]
  refine ⟨fun x hx ↦ ?_, ?_, fun _ _ ↦ isAdmissibleMod_two _⟩
  · rcases List.mem_append.mp hx with h | h
    · exact hpos x h
    · simp only [List.mem_singleton] at h; omega
  · rw [List.isChain_append]
    refine ⟨hchain, List.IsChain.singleton a, fun p hp q hq ↦ ?_⟩
    rw [Option.mem_def] at hp hq; obtain rfl : a = q := Option.some.inj hq
    rw [isAdmissibleStep_iff]; exact hlast p hp

private def checkDegMulBound (k : ℕ) : Bool :=
  (admDegList (49 - 2 ^ k) (49 - 2 ^ k)).all fun L ↦
    match L.getLast? with
    | none => true
    | some p => if p < 2 * 2 ^ k then
        decide ((L ++ [2 ^ k]).length + muStar (L ++ [2 ^ k]) ≤ 120) &&
          !f49WordAux 120 (L ++ [2 ^ k])
      else true

private lemma f49_check_all :
    checkDegMulBound 0 = true ∧ checkDegMulBound 1 = true ∧ checkDegMulBound 2 = true := by
  decide

private lemma f49_mul_sq_of_bound {k : ℕ} (hcheck : checkDegMulBound k = true)
    (h2k : 0 < 2 ^ k) (hne49 : 2 ^ k ≠ 49) (hne12 : 2 ^ k ≠ 12) (hne15 : 2 ^ k ≠ 15)
    (I : AdmissibleSqIndex) : f49 (steenrodWord I.1 * steenrodSqGen (2 ^ k)) = 0 := by
  by_cases hdeg : multiIndexDegree I.1 = 49 - 2 ^ k
  · by_cases hle : ∀ p ∈ I.1.getLast?, 2 * 2 ^ k ≤ p
    · rw [← steenrodWord_singleton, ← steenrodWord_append]
      refine f49_steenrodWord_eq_zero_of_admissible (isAdmissible_append_of_le I.2 h2k hle)
        ⟨?_, ?_, ?_⟩ <;> intro heq <;> have hgl := congrArg List.getLast? heq <;>
        rw [List.getLast?_append_of_ne_nil I.1 (by simp)] at hgl <;> simp at hgl <;> omega
    · push Not at hle; obtain ⟨p, hp, hplt⟩ := hle
      have hhead : ∀ i ∈ I.1.head?, i ≤ 49 - 2 ^ k := fun i hi ↦ by
        have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) i (List.mem_of_head? hi)
        rw [← multiIndexDegree_def, hdeg] at this; exact this
      have hb := List.all_eq_true.mp hcheck I.1 (mem_admDegList_iff.mpr ⟨I.2, hdeg, hhead⟩)
      rw [Option.mem_def] at hp
      simp only [hp, hplt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hb
      rw [← steenrodWord_singleton, ← steenrodWord_append,
        f49_steenrodWord_eq_f49WordAux 120 (I.1 ++ [2 ^ k]) hb.1, hb.2]; rfl
  · rw [← steenrodWord_singleton (2 ^ k)]
    have hdegk : multiIndexDegree I.1 + multiIndexDegree [2 ^ k] ≠ 49 := by
      simp only [multiIndexDegree_cons, multiIndexDegree_nil, add_zero]
      by_cases hle49 : 2 ^ k ≤ 49 <;> omega
    exact f49_eq_zero_of_mem_steenrodDegSubmodule hdegk
      (mul_mem_steenrodDegSubmodule (steenrodWord_mem_steenrodDegSubmodule I.1)
        (steenrodWord_mem_steenrodDegSubmodule [2 ^ k]))

/-- `f49` vanishes on all products `steenrodWord I.1 * steenrodSqGen (2 ^ k)` for `k ≤ 2`. -/
theorem f49_mul_two_pow_eq_zero {k : ℕ} (hk : k ≤ 2) (I : AdmissibleSqIndex) :
    f49 (steenrodWord I.1 * steenrodSqGen (2 ^ k)) = 0 := by
  interval_cases k
  · exact f49_mul_sq_of_bound f49_check_all.1 (by omega) (by omega) (by omega) (by omega) I
  · exact f49_mul_sq_of_bound f49_check_all.2.1 (by omega) (by omega) (by omega) (by omega) I
  · exact f49_mul_sq_of_bound f49_check_all.2.2 (by omega) (by omega) (by omega) (by omega) I

/-- `f49` vanishes identically on the left augmentation ideal
$\mathcal{A}\overline{\mathcal{A}_2}$. -/
theorem f49_eq_zero_of_mem_leftAugIdeal {x : ModTwoSteenrodAlgebra}
    (hx : x ∈ steenrodLeftAugIdeal (steenrodSubalgAn 2)) : f49 x = 0 := by
  rw [steenrodLeftAugIdeal_an_eq_span 2] at hx
  have hmul : ∀ b : ModTwoSteenrodAlgebra, f49 (b * x) = 0 := by
    induction hx using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨k, rfl⟩ := hy; intro b
      have hmem : b ∈ Submodule.span (ZMod 2)
          (Set.range fun I : AdmissibleSqIndex ↦ steenrodWord I.1) := by
        rw [span_admissibleSqIndex_steenrodWord_eq_top]; trivial
      induction hmem using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨I, rfl⟩ := hx; exact f49_mul_two_pow_eq_zero (Nat.lt_succ_iff.mp k.2) I
      | zero => rw [zero_mul, map_zero]
      | add _ _ _ _ h1 h2 => rw [add_mul, map_add, h1, h2, add_zero]
      | smul c _ _ h1 => rw [Algebra.smul_mul_assoc, map_smul, h1, smul_zero]
    | zero => intro b; rw [mul_zero, map_zero]
    | add _ _ _ _ h1 h2 => intro b; rw [mul_add, map_add, h1 b, h2 b, add_zero]
    | smul a _ _ hy => intro b; rw [smul_eq_mul, ← mul_assoc]; exact hy (b * a)
  simpa only [one_mul] using hmul 1

/-- In $\mathcal{A}//\mathcal{A}_2$, the class of $\mathrm{Sq}^{49}$ is nonzero. -/
theorem a2Quot_deg49_ne_zero :
    steenrodHopfQuotMap (steenrodSubalgAn 2) (steenrodSqGen 49) ≠ 0 := by
  intro h0; rw [steenrodHopfQuotMap_eq_zero_iff] at h0
  exact one_ne_zero (f49_steenrodSqGen_49.symm.trans (f49_eq_zero_of_mem_leftAugIdeal h0))

/-- Counterexample in degree $49$: the naive basis candidates do not span
$\mathcal{A}//\mathcal{A}_2$. -/
theorem naive_a2_basis_false_at_deg49 :
    Submodule.span (ZMod 2)
      (Set.range fun I : { I : AdmissibleSqIndex //
          (∀ i ∈ I.1.getLast?, 8 ≤ i) ∧ (∀ i ∈ I.1, 3 ≤ (i - 1).popcount) } ↦
        steenrodHopfQuotMap (steenrodSubalgAn 2) (steenrodWord I.1.1)) ≠ ⊤ := by
  intro htop
  have hmem : steenrodHopfQuotMap (steenrodSubalgAn 2) (steenrodSqGen 49) ∈
      (⊤ : Submodule (ZMod 2) _) := trivial
  rw [← htop] at hmem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let π := (steenrodHopfQuotMap (steenrodSubalgAn 2)).restrictScalars (ZMod 2)
  have hdiff : (c.sum fun I a ↦ a • steenrodWord I.1.1) - steenrodSqGen 49 ∈
      steenrodLeftAugIdeal (steenrodSubalgAn 2) := by
    rw [← steenrodHopfQuotMap_eq_iff]
    change π (c.sum fun I a ↦ a • steenrodWord I.1.1) = π (steenrodSqGen 49)
    rw [Finsupp.sum, map_sum]; simp_rw [map_smul]; rw [Finsupp.sum] at hc; exact hc
  have h0 := f49_eq_zero_of_mem_leftAugIdeal hdiff
  have hcsum : f49 (c.sum fun I a ↦ a • steenrodWord I.1.1) = 0 := by
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    have hne : multiIndexDegree I.1.1 ≠ 49 :=
      fun hdeg ↦ no_naive_a2_basis_deg49 ⟨I.1, hdeg, I.2.1, I.2.2⟩
    rw [map_smul, f49_eq_zero_of_mem_steenrodDegSubmodule hne
      (steenrodWord_mem_steenrodDegSubmodule I.1.1), smul_zero]
  rw [map_sub, hcsum, f49_steenrodSqGen_49, zero_sub, neg_eq_zero] at h0
  exact one_ne_zero h0

end Papers.arxiv_2401_06615
