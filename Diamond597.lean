import FormalConjectures.ErdosProblems.«597»

/-!
# `ω₁² → (ω₁·ω, K₄ − e)²`, and hence `(ω₁·ω, C₄)`

Erdős problem 597, finite case, first cases beyond the triangle.

I follow the Erdős–Hajnal argument for `ω₁² → (ω₁·ω, 3)²` (the version filed on Left to Solve as
`Erdos597.erdos_597.variants.erdos_hajnal`). That argument uses triangle-freeness only through
"every blue neighbourhood is independent". I replace it by: "every blue neighbourhood splits into `n`
independent classes" (`Col n`). In the two places where an independent set inside a neighbourhood is
needed, one class of the neighbourhood is uncountable (row step) or uncountable in infinitely many rows
(pigeonhole over `n` classes, `many_rows`). A graph with no `K₄ − e` has every neighbourhood of maximum
degree ≤ 1, hence `n = 2`.
-/
open Set Ordinal Cardinal
universe u
namespace EH597

private abbrev W := (ω₁ : Ordinal.{u}).ToType
private abbrev V := (ω : Ordinal.{u}).ToType

private theorem w_big : ¬ (univ : Set W.{u}).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_univ, Cardinal.mk_toType, Ordinal.card_omega]
  exact not_le.mpr Cardinal.aleph0_lt_aleph_one

private theorem w_iic (x : W) : (Iic x).Countable := by
  have h : (Iio x).Countable := by
    apply Cardinal.le_aleph0_iff_set_countable.mp
    apply Cardinal.lt_aleph_one_iff.mp
    have a := Cardinal.mk_Iio_lt x (by simp [W])
    simpa [W] using a
  simpa only [Set.Iio_insert] using h.insert x

private instance v_count : Countable V.{u} := by
  apply Cardinal.mk_le_aleph0_iff.mp
  simp [V]

private theorem count_slice {α : Type*} (X : Set α) (hX : ¬X.Countable) (f : α → ℕ) :
    ∃ n : ℕ, ¬ {x ∈ X | f x = n}.Countable := by
  by_contra! h
  apply hX
  apply (countable_iUnion h).mono
  intro a ha
  exact mem_iUnion.mpr ⟨f a, ha, rfl⟩

/-- Thin an uncountable family of finite sets until all but finitely many coordinates
occur only countably often. Maximize the size of a common finite subset. -/
private theorem thin {α β : Type*} (X : Set α) (hX : ¬X.Countable) (F : α → Finset β) :
    ∃ (Y : Set α) (r : Finset β), Y ⊆ X ∧ ¬Y.Countable ∧
      ∀ b ∉ r, {x ∈ Y | b ∈ F x}.Countable := by
  classical
  obtain ⟨n, hn⟩ := count_slice X hX (fun x => (F x).card)
  let U := {x ∈ X | (F x).card = n}
  let P (k : ℕ) := ∃ r : Finset β, r.card = k ∧ ¬ {x ∈ U | r ⊆ F x}.Countable
  have p0 : P 0 := ⟨∅, rfl, by simpa [U] using hn⟩
  obtain ⟨r, hr, hY⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) p0
  refine ⟨_, r, fun x hx => hx.1.1, hY, ?_⟩
  intro b hb
  by_contra H
  let T := {x ∈ U | insert b r ⊆ F x}
  have ht : ¬T.Countable := fun h => H (h.mono (fun x hx =>
    (show x ∈ T from ⟨hx.1.1, Finset.insert_subset_iff.mpr ⟨hx.2, hx.1.2⟩⟩)))
  obtain ⟨x,hx⟩ : T.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h => ht (h ▸ countable_empty)
  have hle : (insert b r).card ≤ n := (Finset.card_le_card hx.2).trans_eq hx.1.2
  refine Nat.findGreatest_is_greatest (P := P) ?_ hle ⟨_, rfl, ht⟩
  rw [Finset.card_insert_of_notMem hb, hr]
  omega

/-- Choose along a well-order with countable initial segments, avoiding countably
many exceptions imposed by each earlier choice. -/
private theorem pick {D : Type*} [LinearOrder D] [WellFoundedLT D]
    (hc : ∀ d : D, (Iio d).Countable) {α : Type*}
    (X : D → Set α) (hX : ∀ d, ¬(X d).Countable)
    (B : D → α → D → Set α) (hB : ∀ i a, a ∈ X i → ∀ j, (B i a j).Countable) :
    ∃ f : D → α, (∀ i, f i ∈ X i) ∧ ∀ i j, i < j → f j ∉ B i (f i) j := by
  classical
  have step (j : D) (g : ∀ i, i < j → X i) :
      ∃ x : X j, ∀ i (h : i < j), x.val ∉ B i (g i h).val j := by
    let T := ⋃ i : Iio j, B i.val (g i.val i.property).val j
    have : Countable (Iio j) := hc j
    have hT : T.Countable := countable_iUnion fun i => hB _ _ (g _ i.property).property _
    have hns : ¬ X j ⊆ T := fun h => hX j (hT.mono h)
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hns
    exact ⟨⟨x,hx⟩, fun i hi hm => hn (mem_iUnion.mpr ⟨⟨i,hi⟩,hm⟩)⟩
  let f : (j : D) → X j := wellFounded_lt.fix fun j g => (step j g).choose
  refine ⟨fun j => (f j).val, fun j => (f j).property, ?_⟩
  intro i j hij
  have heq : f j = (step j (fun i _ => f i)).choose := WellFounded.fix_eq _ _ _
  exact (show (f j).val ∉ B i (f i).val j from by
    nth_rw 1 [heq]
    exact (step j (fun i _ => f i)).choose_spec i hij)

private theorem emb_big {X : Set W.{u}} (hX : ¬ X.Countable) :
    ∃ f : W.{u} → W.{u}, StrictMono f ∧ ∀ x, f x ∈ X := by
  have h : typeLT W ≤ typeLT X := by
    calc
      _ = (ℵ₁ : Cardinal.{u}).ord := (Ordinal.type_toType _).trans (Cardinal.ord_aleph 1).symm
      _ ≤ _ := Cardinal.ord_le.mpr (by simpa only [Ordinal.card_type, Cardinal.aleph_one_le_iff, lt_iff_not_ge, Cardinal.le_aleph0_iff_set_countable] using hX)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp h
  exact ⟨fun x => (e x).val, fun _ _ h => e.map_rel_iff.mpr h, fun x => (e x).property⟩

private theorem emb_inf {X : Set W.{u}} (hX : X.Infinite) :
    ∃ f : V.{u} → W.{u}, StrictMono f ∧ ∀ x, f x ∈ X := by
  have := hX.to_subtype
  have h : typeLT V.{u} ≤ typeLT X := by
    rw [Ordinal.type_toType, ← Cardinal.ord_aleph0, Cardinal.ord_le, Ordinal.card_type]
    exact Cardinal.aleph0_le_mk _
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp h
  exact ⟨fun x => (e x).val, fun _ _ h => e.map_rel_iff.mpr h, fun x => (e x).property⟩


private theorem big_diff {α : Type*} {X T : Set α} (hX : ¬X.Countable) (hT : T.Countable) :
    ¬(X \ T).Countable := by
  intro h
  apply hX
  exact (h.union hT).mono (fun x hx => by by_cases ht : x ∈ T <;> simp [hx, ht])

private theorem free_rows (R : W.{u} → Finset W.{u}) :
    ∃ f : V.{u} → W.{u}, StrictMono f ∧ ∀ i j, i ≠ j → f j ∉ R (f i) := by
  classical
  obtain ⟨Y, r, _, hY, hrare⟩ := thin univ w_big R
  let U := Y \ (↑r : Set W)
  have hU : ¬U.Countable := big_diff hY r.finite_toSet.countable
  let B (a : W.{u}) := Iic a ∪ (↑(R a) : Set W) ∪ {x ∈ Y | a ∈ R x}
  have hB (a : W) (ha : a ∈ U) : (B a).Countable :=
    ((w_iic a).union (R a).finite_toSet.countable).union (hrare a ha.2)
  obtain ⟨f,hf,h⟩ := pick (D := V.{u}) (fun _ => to_countable _)
    (fun _ => U) (fun _ => hU) (fun _ a _ => B a) (fun _ a ha _ => hB a ha)
  refine ⟨f, fun i j hij => lt_of_not_ge (fun hle => h i j hij (Or.inl (Or.inl hle))), ?_⟩
  intro i j hij hm
  rcases lt_or_gt_of_ne hij with hl|hl
  · exact h i j hl (Or.inl (Or.inr hm))
  · exact h j i hl (Or.inr ⟨(hf i).1, hm⟩)

private abbrev Edge := W.{u} → W.{u} → W.{u} → W.{u} → Prop

private def Pattern (E : Edge.{u}) : Prop :=
  ∃ (f : V.{u} → W.{u}) (c : V.{u} → W.{u} → W.{u}), StrictMono f ∧
    (∀ i, StrictMono (c i)) ∧ ∀ i a j b, ¬E (f i) (c i a) (f j) (c j b)

/-- Neighbourhood condition: the neighbourhood of every vertex splits into `n` independent classes. -/
private def Col (n : ℕ) (E : Edge.{u}) : Prop :=
  ∀ i a, ∃ col : W.{u} → W.{u} → Fin n, ∀ j b k c,
    E i a j b → E i a k c → E j b k c → col j b ≠ col k c

/-- If one vertex sees uncountably many points in each of infinitely many rows,
its neighbourhood already contains the desired independent rectangle (one colour class
of the neighbourhood is uncountable in infinitely many rows). -/
private theorem many_rows (n : ℕ) (E : Edge.{u}) (hn : Col n E)
    (X : W.{u} → Set W.{u}) (i a : W.{u})
    (hinf : {j | ¬{b ∈ X j | E i a j b}.Countable}.Infinite) : Pattern E := by
  classical
  obtain ⟨col, hcol⟩ := hn i a
  let D := {j | ¬{b ∈ X j | E i a j b}.Countable}
  let Z (s : Fin n) (j : W.{u}) := {b ∈ X j | E i a j b ∧ col j b = s}
  let Ds (s : Fin n) := {j | ¬ (Z s j).Countable}
  have hsub : D ⊆ ⋃ s, Ds s := by
    intro j hj
    by_contra hnot
    simp only [Set.mem_iUnion, not_exists] at hnot
    apply hj
    refine (Set.countable_iUnion (t := fun s : Fin n => Z s j) (fun s => ?_)).mono ?_
    · exact not_not.mp (hnot s)
    · intro b hb
      exact Set.mem_iUnion.mpr ⟨col j b, hb.1, hb.2, rfl⟩
  have hex : ∃ s, (Ds s).Infinite := by
    by_contra h
    push Not at h
    exact hinf ((Set.finite_iUnion (fun s => h s)).subset hsub)
  obtain ⟨s, hs⟩ := hex
  obtain ⟨f, hf, hmem⟩ := emb_inf hs
  have hx (j : V.{u}) := emb_big (X := Z s (f j)) (hmem j)
  choose c hc hm using hx
  refine ⟨f, c, hf, hc, fun j b k d he => ?_⟩
  have h1 := hm j b
  have h2 := hm k d
  exact hcol _ _ _ _ h1.2.1 h2.2.1 he (h1.2.2.trans h2.2.2.symm)

private theorem lex_initial (d : W.{u} ×ₗ V.{u}) : (Iio d).Countable := by
  have h := ((w_iic (ofLex d).1).prod (countable_univ (α := V.{u}))).image toLex
  refine h.mono ?_
  intro e he
  exact ⟨ofLex e, ⟨(Prod.Lex.lt_iff.mp he).elim le_of_lt (fun h => h.1.le), trivial⟩, rfl⟩

/-- A rectangle of uncountable rows with countable adjacency in every row admits
a monochromatic subrectangle. Enumerate heights before rows, so all prior
constraints form a countable union. -/
private theorem sparse (E : Edge.{u}) (hsym : ∀ i a j b, E i a j b → E j b i a)
    (hloop : ∀ i a, ¬E i a i a)
    (f : V.{u} → W.{u}) (hf : StrictMono f) (X : V.{u} → Set W.{u})
    (hX : ∀ i, ¬(X i).Countable)
    (hs : ∀ i a, a ∈ X i → ∀ j, {b ∈ X j | E (f i) a (f j) b}.Countable) :
    Pattern E := by
  let row (d : W.{u} ×ₗ V.{u}) := (ofLex d).2
  let B (d : W.{u} ×ₗ V.{u}) (a : W) (e : W.{u} ×ₗ V.{u}) :=
    Iic a ∪ {b ∈ X (row e) | E (f (row d)) a (f (row e)) b}
  obtain ⟨c, hc, hb⟩ := pick lex_initial (fun d => X (row d)) (fun d => hX _)
    B (fun d a ha e => (w_iic a).union (hs _ _ ha _))
  refine ⟨f, fun i a => c (toLex (a,i)), hf, ?_, ?_⟩
  · intro i a b hab
    exact lt_of_not_ge fun hn => hb _ _ (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hab)) (Or.inl hn)
  · intro i a j b he
    let d := toLex (a,i)
    let e := toLex (b,j)
    rcases lt_trichotomy d e with h|h|h
    · exact hb d e h (Or.inr ⟨hc e, he⟩)
    · have hij : i = j := congrArg (fun x => (ofLex x).2) h
      have hab : a = b := congrArg (fun x => (ofLex x).1) h
      subst j; subst b
      exact hloop _ _ he
    · exact hb e d h (Or.inr ⟨hc d, hsym _ _ _ _ he⟩)

private theorem rectangle (n : ℕ) (E : Edge.{u})
    (hsym : ∀ i a j b, E i a j b → E j b i a) (hloop : ∀ i a, ¬E i a i a)
    (hn : Col n E) :
    Pattern E := by
  classical
  by_contra h
  have row (i : W.{u}) : ∃ X : Set W.{u}, ¬X.Countable ∧
      ∀ a ∈ X, {b ∈ X | E i a i b}.Countable := by
    by_cases hex : ∃ t, ¬ {b | E i t i b}.Countable
    · obtain ⟨t,ht⟩ := hex
      obtain ⟨col, hcol⟩ := hn i t
      obtain ⟨k, hk⟩ := count_slice _ ht (fun b => (col i b : ℕ))
      refine ⟨{b ∈ {b | E i t i b} | (col i b : ℕ) = k}, hk, ?_⟩
      intro a ha
      apply countable_empty.mono
      intro b hb
      exact absurd (Fin.ext (ha.2.trans hb.1.2.symm)) (hcol i a i b ha.1 hb.1.1 hb.2)
    · push Not at hex
      exact ⟨univ, w_big, fun a _ => (hex a).mono (fun _ h => h.2)⟩
  choose X hX hrow using row
  let D (i a : W.{u}) := {j | ¬ {b ∈ X j | E i a j b}.Countable}
  have hD (i a : W.{u}) : (D i a).Finite :=
    by_contra fun hi => h (many_rows n E hn X i a hi)
  let F (i a : W.{u}) := (hD i a).toFinset
  have memF (i a j : W.{u}) : j ∈ F i a ↔ ¬ {b ∈ X j | E i a j b}.Countable :=
    (hD i a).mem_toFinset
  have th (i : W.{u}) := thin (X i) (hX i) (F i)
  choose Y r hYX hY hr using th
  obtain ⟨f, hf, hfree⟩ := free_rows r
  let T (i j : V.{u}) := if i = j then (∅ : Set W.{u})
    else {a ∈ Y (f i) | f j ∈ F (f i) a}
  have ht (i j : V.{u}) : (T i j).Countable := by
    by_cases he : i = j
    · simp [T,he]
    · simpa [T,he] using hr (f i) (f j) (hfree i j he)
  let U (i : V.{u}) := Y (f i) \ ⋃ j, T i j
  apply h (sparse E hsym hloop f hf U (fun i => big_diff (hY _) (countable_iUnion (ht i))) ?_)
  intro i a ha j
  have hsub (j : V.{u}) : U j ⊆ X (f j) := fun b hb => hYX _ hb.1
  have hcnt : {b ∈ X (f j) | E (f i) a (f j) b}.Countable := by
    by_cases he : i = j
    · subst j; exact hrow _ _ (hsub _ ha)
    · by_contra H
      exact ha.2 (mem_iUnion.mpr ⟨j, by simpa [T,he] using And.intro ha.1 ((memF ..).mpr H)⟩)
  apply hcnt.mono
  intro b hb
  exact And.intro (hsub _ hb.1) hb.2


theorem col_rel (n : ℕ)
    (red blue : SimpleGraph (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType) (hcomp : IsCompl red blue)
    (hcol : ∀ v : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType, ∃ col : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType → Fin n,
      ∀ x y, blue.Adj v x → blue.Adj v y → blue.Adj x y → col x ≠ col y) :
    ∃ s, red.IsClique s ∧ typeLT s = ω_ 1 * ω := by
  classical
  let A := (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType
  have htype : typeLT (W.{0} ×ₗ W.{0}) = typeLT A := by
    change type (Prod.Lex (α := W.{0}) (β := W.{0}) (· < ·) (· < ·)) = _
    rw [type_prod_lex, type_toType, type_toType]
    simp [pow_two]
  obtain ⟨e⟩ := Ordinal.type_eq.mp htype
  let loc (i a : W.{0}) : A := e (toLex (i,a))
  let E : Edge.{0} := fun i a j b => blue.Adj (loc i a) (loc j b)
  have hn : Col n E := by
    intro i a
    obtain ⟨col, h⟩ := hcol (loc i a)
    exact ⟨fun j b => col (loc j b), fun j b k c h1 h2 h3 => h _ _ h1 h2 h3⟩
  obtain ⟨f, c, hf, hc, hnone⟩ := rectangle n E (fun _ _ _ _ h => h.symm)
    (fun _ _ he => he.ne rfl) hn
  let g (x : V.{0} ×ₗ W.{0}) : A := loc (f (ofLex x).1) (c (ofLex x).1 (ofLex x).2)
  have hg : StrictMono g := by
    intro x y h
    apply e.map_rel_iff.mpr
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases Prod.Lex.lt_iff.mp h with h|⟨he,h⟩
    · exact Or.inl (hf h)
    · exact Or.inr ⟨congrArg f he, by simp only [he]; exact hc _ h⟩
  refine ⟨Set.range g, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hne
    have hab : (red ⊔ blue).Adj (g x) (g y) := by rw [hcomp.sup_eq_top]; exact hne
    exact hab.resolve_right (hnone _ _ _ _)
  · have ht := (hg.orderIso g).toRelIsoLT.ordinalType_congr
    calc
      _ = typeLT (V.{0} ×ₗ W.{0}) := ht.symm
      _ = ω_ 1 * ω := by
        change type (Prod.Lex (α := V.{0}) (β := W.{0}) (· < ·) (· < ·)) = _
        rw [type_prod_lex, type_toType, type_toType]

end EH597

open Erdos597 in
/-- `K₄ − e`: the 4-cycle `0-1-2-3-0` with the chord `1-3`. -/
def diamond : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0,1), s(1,2), s(2,3), s(3,0), s(1,3)}

open Erdos597 in
/-- A graph with no blue `K₄ − e` has all neighbourhoods 2-colourable. -/
private theorem diamond_col
    (blue : SimpleGraph (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType)
    (hno : ¬ ∃ f : Fin 4 → (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType, Function.Injective f ∧
      ∀ a b, diamond.Adj a b → blue.Adj (f a) (f b))
    (v : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType) :
    ∃ col : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType → Fin 2,
      ∀ x y, blue.Adj v x → blue.Adj v y → blue.Adj x y → col x ≠ col y := by
  classical
  -- every neighbour of `v` has at most one neighbour inside `N(v)`
  have uniq : ∀ x y z, blue.Adj v x → blue.Adj v y → blue.Adj v z → blue.Adj x y → blue.Adj x z →
      y = z := by
    intro x y z hx hy hz hxy hxz
    by_contra hyz
    apply hno
    refine ⟨![y, v, z, x], ?_, ?_⟩
    · have := hx.ne; have := hy.ne; have := hz.ne; have := hxy.ne; have := hxz.ne
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
    · intro a b hab
      simp only [diamond, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff] at hab
      fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.adj_comm]
  let col : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType → Fin 2 :=
    fun x => if ∃ p, blue.Adj v p ∧ blue.Adj x p ∧ p < x then 1 else 0
  refine ⟨col, ?_⟩
  intro x y hx hy hxy
  have key : ∀ x y, blue.Adj v x → blue.Adj v y → blue.Adj x y → y < x → col x = 1 ∧ col y = 0 := by
    intro x y hx hy hxy hlt
    constructor
    · exact if_pos ⟨y, hy, hxy, hlt⟩
    · refine if_neg ?_
      rintro ⟨p, hp, hyp, hpy⟩
      have : x = p := uniq y x p hy hx hp hxy.symm hyp
      subst this
      exact absurd (hlt.trans hpy) (lt_irrefl _)
  rcases lt_trichotomy x y with h|h|h
  · have := key y x hy hx hxy.symm h; omega
  · exact absurd h hxy.ne
  · have := key x y hx hy hxy h; omega

open Erdos597 in
theorem diamond_rel : OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) diamond := by
  intro red blue hcomp
  by_cases hno : ∃ f : Fin 4 → (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType, Function.Injective f ∧
      ∀ a b, diamond.Adj a b → blue.Adj (f a) (f b)
  · exact Or.inr hno
  · exact Or.inl (EH597.col_rel 2 red blue hcomp (diamond_col blue hno))

open Erdos597 in
/-- Transport along an injective homomorphism: `G ⊆ G'` gives `P(G') → P(G)`. -/
theorem rel_mono {W W' : Type} {G : SimpleGraph W} {G' : SimpleGraph W'} (g : W → W')
    (hg : Function.Injective g) (hadj : ∀ a b, G.Adj a b → G'.Adj (g a) (g b))
    (h : OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G') :
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) G := by
  intro red blue hc
  rcases h red blue hc with h1 | ⟨f, hf, hf'⟩
  · exact Or.inl h1
  · exact Or.inr ⟨f ∘ g, hf.comp hg, fun a b hab => hf' _ _ (hadj a b hab)⟩

open Erdos597 in
/-- The 4-cycle. -/
theorem c4_rel : OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (SimpleGraph.cycleGraph 4) :=
  rel_mono (G' := diamond) id Function.injective_id (by
    intro a b h
    simp only [id, diamond, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff]
    revert a b; decide) diamond_rel


/-- The book graph with `m` pages: an edge `0-1` together with `m` further vertices, each joined to both. -/
def book (m : ℕ) : SimpleGraph (Fin (m + 2)) where
  Adj a b := a ≠ b ∧ (a.val < 2 ∨ b.val < 2)
  symm := ⟨fun _ _ h => And.intro h.1.symm h.2.symm⟩
  loopless := ⟨fun a h => h.1 rfl⟩

open Erdos597 in
/-- A graph with no blue book with `m+1` pages has, in the neighbourhood of every vertex,
a colouring with `m+1` colours (greedy, along the well order). -/
private theorem book_col (m : ℕ)
    (blue : SimpleGraph (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType)
    (hno : ¬ ∃ f : Fin (m + 1 + 2) → (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType, Function.Injective f ∧
      ∀ a b, (book (m + 1)).Adj a b → blue.Adj (f a) (f b))
    (v : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType) :
    ∃ col : (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType → Fin (m + 1),
      ∀ x y, blue.Adj v x → blue.Adj v y → blue.Adj x y → col x ≠ col y := by
  classical
  let A := (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType
  -- common neighbourhoods of an edge `v x` have at most `m` elements
  have small : ∀ x, blue.Adj v x → ∀ S : Finset A, (∀ y ∈ S, blue.Adj v y ∧ blue.Adj x y) → S.card ≤ m := by
    intro x hx S hS
    by_contra hlt
    push Not at hlt
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show m + 1 ≤ S.card from hlt)
    let e : T ≃ Fin (m + 1) := T.equivFin.trans (finCongr hT)
    apply hno
    let f : Fin (m + 1 + 2) → A := fun j =>
      if h0 : j.val = 0 then v else if h1 : j.val = 1 then x else
        (e.symm ⟨j.val - 2, by omega⟩ : T).val
    have hfT : ∀ j : Fin (m + 1 + 2), 2 ≤ j.val → f j ∈ T := by
      intro j hj
      have h0 : ¬ j.val = 0 := by omega
      have h1 : ¬ j.val = 1 := by omega
      simp only [f, h0, h1, dite_false]
      exact (e.symm _).property
    have hf0 : f 0 = v := by simp [f]
    have hf1 : f 1 = x := by simp [f]
    refine ⟨f, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
      · have : a.val = 0 ∨ a.val = 1 := by omega
        have : b.val = 0 ∨ b.val = 1 := by omega
        rcases ‹a.val = 0 ∨ a.val = 1› with h|h <;> rcases ‹b.val = 0 ∨ b.val = 1› with h'|h'
        · exact Fin.ext (h.trans h'.symm)
        · have e1 : a = 0 := Fin.ext h
          have e2 : b = 1 := Fin.ext h'
          subst e1; subst e2; rw [hf0, hf1] at hab; exact absurd hab hx.ne
        · have e1 : a = 1 := Fin.ext h
          have e2 : b = 0 := Fin.ext h'
          subst e1; subst e2; rw [hf0, hf1] at hab; exact absurd hab.symm hx.ne
        · exact Fin.ext (h.trans h'.symm)
      · have ha' : a = 0 ∨ a = 1 := by
          rcases (by omega : a.val = 0 ∨ a.val = 1) with h|h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have hbT := hS _ (hTS (hfT b (by omega)))
        rcases ha' with rfl|rfl
        · rw [hf0] at hab; rw [← hab] at hbT; exact absurd hbT.1 (SimpleGraph.irrefl _)
        · rw [hf1] at hab; rw [← hab] at hbT; exact absurd hbT.2 (SimpleGraph.irrefl _)
      · have hb' : b = 0 ∨ b = 1 := by
          rcases (by omega : b.val = 0 ∨ b.val = 1) with h|h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        have haT := hS _ (hTS (hfT a (by omega)))
        rcases hb' with rfl|rfl
        · rw [hf0] at hab; rw [hab] at haT; exact absurd haT.1 (SimpleGraph.irrefl _)
        · rw [hf1] at hab; rw [hab] at haT; exact absurd haT.2 (SimpleGraph.irrefl _)
      · have h1 : f a ∈ T := hfT a (by omega)
        have h2 : f b ∈ T := hfT b (by omega)
        have hab' : (⟨f a, h1⟩ : T) = ⟨f b, h2⟩ := Subtype.ext hab
        have : e ⟨f a, h1⟩ = e ⟨f b, h2⟩ := by rw [hab']
        have ha2 : ¬ a.val = 0 := by omega
        have ha3 : ¬ a.val = 1 := by omega
        have hb2 : ¬ b.val = 0 := by omega
        have hb3 : ¬ b.val = 1 := by omega
        have hfval : ∀ j : Fin (m + 1 + 2), (hj : 2 ≤ j.val) →
            f j = (e.symm ⟨j.val - 2, by omega⟩ : T).val := by
          intro j hj
          simp only [f]
          rw [dif_neg (by omega), dif_neg (by omega)]
        have ea : e ⟨f a, h1⟩ = ⟨a.val - 2, by omega⟩ :=
          (e.symm_apply_eq.mp (Subtype.ext (hfval a (by omega)).symm)).symm
        have eb : e ⟨f b, h2⟩ = ⟨b.val - 2, by omega⟩ :=
          (e.symm_apply_eq.mp (Subtype.ext (hfval b (by omega)).symm)).symm
        rw [ea, eb] at this
        have := congrArg Fin.val this
        simp only at this
        exact Fin.ext (by omega)
    · intro a b hab
      obtain ⟨hne, hab⟩ := hab
      have key : ∀ j : Fin (m + 1 + 2), 2 ≤ j.val → blue.Adj v (f j) ∧ blue.Adj x (f j) :=
        fun j hj => hS _ (hTS (hfT j hj))
      have hvx : blue.Adj (f 0) (f 1) := by rw [hf0, hf1]; exact hx
      by_cases ha : a.val < 2 <;> by_cases hb : b.val < 2
      · have h : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 := by
          rcases (by omega : a.val = 0 ∨ a.val = 1) with h|h <;>
          rcases (by omega : b.val = 0 ∨ b.val = 1) with h'|h'
          · exact absurd (Fin.ext (h.trans h'.symm)) hne
          · exact Or.inl ⟨Fin.ext h, Fin.ext h'⟩
          · exact Or.inr ⟨Fin.ext h, Fin.ext h'⟩
          · exact absurd (Fin.ext (h.trans h'.symm)) hne
        rcases h with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
        · exact hvx
        · exact hvx.symm
      · have := key b (by omega)
        rcases (by omega : a.val = 0 ∨ a.val = 1) with h|h
        · rw [show a = 0 from Fin.ext h, hf0]; exact this.1
        · rw [show a = 1 from Fin.ext h, hf1]; exact this.2
      · have := key a (by omega)
        rcases (by omega : b.val = 0 ∨ b.val = 1) with h|h
        · rw [show b = 0 from Fin.ext h, hf0]; exact this.1.symm
        · rw [show b = 1 from Fin.ext h, hf1]; exact this.2.symm
      · omega
  -- greedy colouring along the well order
  have fin_nb : ∀ x, blue.Adj v x → ∃ F : Finset A, (∀ y, blue.Adj v y → blue.Adj x y → y ∈ F) ∧ F.card ≤ m := by
    intro x hx
    have hfin : {y | blue.Adj v y ∧ blue.Adj x y}.Finite := by
      by_contra hinf
      obtain ⟨S, hSsub, hS⟩ := Set.Infinite.exists_subset_card_eq hinf (m + 1)
      have := small x hx S (fun y hy => hSsub hy)
      omega
    refine ⟨hfin.toFinset, fun y h1 h2 => by simp [h1, h2], ?_⟩
    exact small x hx _ (fun y hy => hfin.mem_toFinset.mp hy)
  let step : ∀ x : A, (∀ y, y < x → Fin (m + 1)) → Fin (m + 1) := fun x g =>
    if h : ∃ k : Fin (m + 1), ∀ y (hy : y < x), blue.Adj v y → blue.Adj x y → g y hy ≠ k
    then h.choose else 0
  let col : A → Fin (m + 1) := WellFounded.fix wellFounded_lt step
  have hcol : ∀ x, col x = step x (fun y _ => col y) := fun x => WellFounded.fix_eq _ _ _
  have good : ∀ x, blue.Adj v x → ∀ y, y < x → blue.Adj v y → blue.Adj x y → col y ≠ col x := by
    intro x hx
    have hex : ∃ k : Fin (m + 1), ∀ y (hy : y < x), blue.Adj v y → blue.Adj x y → col y ≠ k := by
      obtain ⟨F, hF, hcard⟩ := fin_nb x hx
      by_contra hno'
      push Not at hno'
      have hsub : (Finset.univ : Finset (Fin (m + 1))) ⊆ F.image col := by
        intro k _
        obtain ⟨y, hy, h1, h2, hk⟩ := hno' k
        exact Finset.mem_image.mpr ⟨y, hF y h1 h2, hk⟩
      have := Finset.card_le_card hsub
      have := Finset.card_image_le (s := F) (f := col)
      simp at *
      omega
    intro y hy h1 h2
    have hs : step x (fun y _ => col y) = hex.choose := dif_pos hex
    rw [hcol x, hs]
    exact hex.choose_spec y hy h1 h2
  refine ⟨col, ?_⟩
  intro x y hx hy hxy
  rcases lt_trichotomy x y with h|h|h
  · exact good y hy x h hx hxy.symm
  · exact absurd h hxy.ne
  · exact (good x hx y h hy hxy).symm

open Erdos597 in
theorem book_rel (m : ℕ) :
    OrdinalGraphRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) * ω) (book (m + 1)) := by
  intro red blue hcomp
  by_cases hno : ∃ f : Fin (m + 1 + 2) → (ω_ 1 ^ (2:ℕ) : Ordinal.{0}).ToType, Function.Injective f ∧
      ∀ a b, (book (m + 1)).Adj a b → blue.Adj (f a) (f b)
  · exact Or.inr hno
  · exact Or.inl (EH597.col_rel (m + 1) red blue hcomp (book_col m blue hno))

#print axioms diamond_rel
#print axioms c4_rel
#print axioms book_rel
