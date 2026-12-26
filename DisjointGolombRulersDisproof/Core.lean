module

public import DisjointGolombRulersDisproof.Defs
public import Mathlib.Tactic

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DisjointGolombRulers

namespace Certificate

def P : Finset ℕ := {1, 4, 10, 18, 20, 33, 40, 44, 45}

def Q : Finset ℕ := {2, 3, 7, 14, 27, 29, 37, 43, 46}

def atlas : ℕ := 2^50 - 2 - 2^2 - 2^8 - 2^48

/-- The host `[1, 49]` with the three marks `2, 8, 48` deleted. -/
def bad : Finset ℕ :=
  (Finset.range 50).filter fun i => atlas.testBit i = true

theorem intervalWitness : HasDGRIn 2 9 (Finset.Icc 1 46) := by
  have hp : IsSidonFinset P := by
    unfold IsSidonFinset
    decide +kernel
  have hq : IsSidonFinset Q := by
    unfold IsSidonFinset
    decide +kernel
  have hd : Disjoint P Q := by
    have h : ∀ a ∈ P, a ∉ Q := by decide +kernel
    rw [Finset.disjoint_left]
    intro a ha
    exact h a ha
  refine ⟨{P, Q}, by decide +kernel, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨by decide +kernel, by decide +kernel, hp⟩
    · exact ⟨by decide +kernel, by decide +kernel, hq⟩
  · intro r hr s hs hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact (hne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hne rfl).elim

theorem unitBit {i : ℕ} (h : (1 : ℕ).testBit i = true) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    have h' : ((1 : ℕ) >>> 1).testBit i = true := by
      rw [Nat.testBit_shiftRight, Nat.add_comm 1 i]
      exact h
    change (0 : ℕ).testBit i = true at h'
    simp at h'

theorem shiftedBit {m g i : ℕ}
    (h : (m <<< g).testBit i = true) :
    g ≤ i ∧ m.testBit (i - g) = true := by
  by_cases hi : g ≤ i
  · exact ⟨hi, by
      simpa [Nat.testBit_shiftLeft, hi, Nat.not_lt.mpr hi] using h⟩
  · have hl : i < g := by omega
    simp [Nat.testBit_shiftLeft, hi, hl] at h

theorem andZero {a b : ℕ}
    (h : ∀ i, a.testBit i = true → b.testBit i = true → False) :
    a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp
  exact h i ha hb

theorem collision {r : Finset ℕ} (hr : IsSidonFinset r)
    {a b i : ℕ} (ha : a ∈ r) (hai : a + i ∈ r)
    (hb : b ∈ r) (hbi : b + i ∈ r) (hi : 0 < i) (hab : a < b) :
    False := by
  rcases hr a ha (b + i) hbi b hb (a + i) hai (by omega) with h | h <;>
    omega

noncomputable def fee (fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 0)
    (fun _ prev n d =>
      cond (n == 0) 0
        (n + prev (cond (d.testBit 1) n (n - 1)) (d >>> 1)))
    fuel

theorem feeBound (fuel : ℕ) (S : Finset ℕ) (t n d : ℕ)
    (hn : n ≤ S.card)
    (hs : ∀ a ∈ S, t < a ∧ d.testBit (a - t) = false) :
    fee fuel n d ≤ ∑ a ∈ S, (a - t) := by
  induction fuel generalizing S t n d with
  | zero =>
    change 0 ≤ _
    exact Nat.zero_le _
  | succ fuel ih =>
    change cond (n == 0) 0
      (n + fee fuel (cond (d.testBit 1) n (n - 1)) (d >>> 1)) ≤ _
    cases hzero : (n == 0) with
    | true =>
      exact Nat.zero_le _
    | false =>
      dsimp only [cond]
      have hc : cond (d.testBit 1) n (n - 1) ≤ (S.erase (t + 1)).card := by
        by_cases he : t + 1 ∈ S
        · have hb := (hs (t + 1) he).2
          rw [show t + 1 - t = 1 by omega] at hb
          rw [hb, Finset.card_erase_of_mem he]
          dsimp only [cond]
          omega
        · have hcard : (S.erase (t + 1)).card = S.card := by simp [he]
          rw [hcard]
          cases d.testBit 1 <;> dsimp only [cond] <;> omega
      have hh : ∀ a ∈ S.erase (t + 1),
          t + 1 < a ∧ (d >>> 1).testBit (a - (t + 1)) = false := by
        intro a ha
        obtain ⟨hne, ha'⟩ := Finset.mem_erase.mp ha
        obtain ⟨hlt, hb⟩ := hs a ha'
        refine ⟨by omega, ?_⟩
        rw [Nat.testBit_shiftRight, show 1 + (a - (t + 1)) = a - t by omega]
        exact hb
      have hrec := ih (S.erase (t + 1)) (t + 1)
        (cond (d.testBit 1) n (n - 1)) (d >>> 1) hc hh
      have hle : (∑ a ∈ S.erase (t + 1), (a - (t + 1))) ≤
          ∑ a ∈ S, (a - (t + 1)) := by
        by_cases he : t + 1 ∈ S
        · have := Finset.add_sum_erase S (fun a => a - (t + 1)) he
          omega
        · simp [he]
      have heq : (∑ a ∈ S, (a - t)) =
          S.card + ∑ a ∈ S, (a - (t + 1)) := by
        calc
          _ = ∑ a ∈ S, (1 + (a - (t + 1))) := by
            apply Finset.sum_congr rfl
            intro a ha
            have := (hs a ha).1
            omega
          _ = _ := by simp [Finset.sum_add_distrib]
      rw [heq]
      exact Nat.add_le_add hn (Nat.le_trans hrec hle)

noncomputable def foldPos {α : Type} (f : ℕ → α → α) (init : α) (n : ℕ) : α :=
  Nat.rec (motive := fun _ => α) init
    (fun k prev => f (k + 1) prev) n

theorem foldPos_mono (f : ℕ → List ℕ → List ℕ)
    (hf : ∀ i acc b, b ∈ acc → b ∈ f i acc) (init : List ℕ) (n : ℕ) :
    ∀ b ∈ init, b ∈ foldPos f init n := by
  induction n with
  | zero =>
    intro b hb
    exact hb
  | succ n ih =>
    intro b hb
    exact hf (n + 1) (foldPos f init n) b (ih b hb)

theorem foldPos_step (f : ℕ → List ℕ → List ℕ)
    (hf : ∀ i acc b, b ∈ acc → b ∈ f i acc) (init : List ℕ) (n i : ℕ)
    (hi0 : 0 < i) (hin : i ≤ n) (b : ℕ)
    (hb : ∀ acc, b ∈ f i acc) :
    b ∈ foldPos f init n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n + 1
    · change b ∈ f (n + 1) (foldPos f init n)
      rw [← he]
      exact hb (foldPos f init n)
    · exact hf (n + 1) (foldPos f init n) b (ih (by omega))

noncomputable def leafCollect (w m : ℕ) (acc : List ℕ) : List ℕ :=
  foldPos (fun x prev =>
    cond (((m <<< x) &&& atlas) == (m <<< x)) ((m <<< x) :: prev) prev)
    acc (w + 1)

theorem leafCollect_mono (w m : ℕ) (acc : List ℕ) :
    ∀ b ∈ acc, b ∈ leafCollect w m acc := by
  apply foldPos_mono
  intro i prev b hb
  cases ((m <<< i) &&& atlas) == (m <<< i)
  · exact hb
  · change b ∈ (m <<< i) :: prev
    simp [hb]

theorem leafCollect_mem (w m x : ℕ) (hx0 : 0 < x) (hxw : x ≤ w + 1)
    (ha : (m <<< x) &&& atlas = m <<< x) (acc : List ℕ) :
    m <<< x ∈ leafCollect w m acc := by
  apply foldPos_step _ _ acc (w + 1) x hx0 hxw
  · intro i prev b hb
    cases ((m <<< i) &&& atlas) == (m <<< i)
    · exact hb
    · change b ∈ (m <<< i) :: prev
      simp [hb]
  · intro prev
    have hbeq : (((m <<< x) &&& atlas) == (m <<< x)) = true := by simp [ha]
    rw [hbeq]
    change m <<< x ∈ (m <<< x) :: prev
    simp

noncomputable def collect (n : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List ℕ)
    (fun w m _ acc => leafCollect w m acc)
    (fun k prev w m d acc =>
      foldPos (fun g cur =>
        cond (((m <<< g) &&& d) == 0)
          (prev (w - g) ((m <<< g) ||| 1) (d ||| (m <<< g)) cur)
          cur) acc (w - fee 9 k d))
    n

theorem collect_mono (n : ℕ) :
    ∀ w m d acc b, b ∈ acc → b ∈ collect n w m d acc := by
  induction n with
  | zero =>
    intro w m _ acc b hb
    exact leafCollect_mono w m acc b hb
  | succ n ih =>
    intro w m d acc b hb
    apply foldPos_mono _ _ acc (w - fee 9 n d) b hb
    intro g cur c hc
    cases ((m <<< g) &&& d) == 0
    · exact hc
    · exact ih (w - g) ((m <<< g) ||| 1) (d ||| (m <<< g)) cur c hc

theorem collect_step (n w m d g b : ℕ)
    (hg0 : 0 < g) (hgw : g ≤ w - fee 9 n d)
    (hclear : (m <<< g) &&& d = 0)
    (hb : ∀ acc, b ∈ collect n (w - g) ((m <<< g) ||| 1) (d ||| (m <<< g)) acc)
    (acc : List ℕ) :
    b ∈ collect (n + 1) w m d acc := by
  apply foldPos_step _ _ acc (w - fee 9 n d) g hg0 hgw b
  · intro i cur c hc
    cases ((m <<< i) &&& d) == 0
    · exact hc
    · exact collect_mono n (w - i) ((m <<< i) ||| 1) (d ||| (m <<< i)) cur c hc
  · intro cur
    have hbeq : (((m <<< g) &&& d) == 0) = true := by simp [hclear]
    rw [hbeq]
    exact hb cur

noncomputable def book : List ℕ := collect 8 48 1 0 []

noncomputable def allList (p : ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ prev => p x && prev) L

theorem allList_spec (p : ℕ → Bool) (L : List ℕ) :
    allList p L = true → ∀ x ∈ L, p x = true := by
  induction L with
  | nil =>
    intro _ x hx
    cases hx
  | cons a as ih =>
    change (p a && allList p as) = true → _
    rw [Bool.and_eq_true]
    rintro ⟨ha, has⟩ x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih has x hx

noncomputable def allInter (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun b bs prev => (b != 0) && allList (fun c => (b &&& c) != 0) bs && prev) L

theorem allInter_spec (L : List ℕ) :
    allInter L = true → ∀ b ∈ L, ∀ c ∈ L, b &&& c ≠ 0 := by
  induction L with
  | nil =>
    intro _ b hb
    cases hb
  | cons a as ih =>
    change ((a != 0) && allList (fun c => (a &&& c) != 0) as && allInter as) = true → _
    simp only [Bool.and_eq_true]
    rintro ⟨ha0, has, htail⟩ b hb c hc
    simp only [List.mem_cons] at hb hc
    rcases hb with rfl | hb <;> rcases hc with rfl | hc
    · intro h0
      have hself : a &&& a = a :=
        Nat.eq_of_testBit_eq fun i => by rw [Nat.testBit_and]; cases a.testBit i <;> rfl
      rw [hself] at h0
      rw [h0] at ha0
      cases ha0
    · intro h0
      have h1 := allList_spec _ as has c hc
      rw [h0] at h1
      cases h1
    · intro h0
      have h1 := allList_spec _ as has b hb
      have hcomm : b &&& a = a &&& b :=
        Nat.eq_of_testBit_eq fun i => by
          rw [Nat.testBit_and, Nat.testBit_and]
          cases b.testBit i <;> cases a.testBit i <;> rfl
      rw [hcomm] at h0
      rw [h0] at h1
      cases h1
    · exact ih htail b hb c hc

theorem intersecting : allInter book = true := by decide +kernel

noncomputable def allPos (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun k prev => p (k + 1) && prev) n

theorem allPos_spec (p : ℕ → Bool) (n : ℕ) :
    allPos p n = true ↔ ∀ i, 0 < i → i ≤ n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi hi'
      omega
    · intro _
      rfl
  | succ n ih =>
    change (p (n + 1) && allPos p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hs⟩ i hi hi'
      by_cases he : i = n + 1
      · rw [he]; exact h
      · exact hs i hi (by omega)
    · intro h
      exact ⟨h (n + 1) (by omega) le_rfl,
        fun i hi hi' => h i hi (by omega)⟩

noncomputable def advance (f : ℕ → ℕ → ℕ → Bool) (w m d g : ℕ) : Bool :=
  cond (((m <<< g) &&& d) == 0)
    (f (w - g) ((m <<< g) ||| 1) (d ||| (m <<< g)))
    true

noncomputable def scan (n : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun w _ _ => (w - 4) == 0)
    (fun k prev w m d => allPos (advance prev w m d) (w - fee 9 k d))
    n

theorem level (n w m d : ℕ) :
    scan (n + 1) w m d = true ↔
      ∀ g, 0 < g → g ≤ w - fee 9 n d →
        advance (scan n) w m d g = true :=
  allPos_spec (advance (scan n) w m d) (w - fee 9 n d)

noncomputable def scanRange (lo len : ℕ) : Bool :=
  allPos (fun k => advance (scan 7) 48 1 0 (lo + k)) len

theorem scan_chunk1 : advance (scan 7) 48 1 0 1 = true := by decide +kernel
theorem scan_chunk2 : advance (scan 7) 48 1 0 2 = true := by decide +kernel
theorem scan_chunk3 : scanRange 2 4 = true := by decide +kernel
theorem scan_chunk4 : scanRange 6 14 = true := by decide +kernel

theorem checked : scan 8 48 1 0 = true := by
  apply (level 7 48 1 0).mpr
  intro i hi hi'
  change i ≤ 20 at hi'
  by_cases h1 : i = 1
  · rw [h1]; exact scan_chunk1
  by_cases h2 : i = 2
  · rw [h2]; exact scan_chunk2
  by_cases h6 : i ≤ 6
  · have h := (allPos_spec _ 4).mp scan_chunk3 (i - 2) (by omega) (by omega)
    rw [show 2 + (i - 2) = i by omega] at h
    exact h
  · have h := (allPos_spec _ 14).mp scan_chunk4 (i - 6) (by omega) (by omega)
    rw [show 6 + (i - 6) = i by omega] at h
    exact h

def Encoded (r : Finset ℕ) : Prop :=
  ∃ b ∈ book, ∀ i, b.testBit i = true → i ∈ r

def Collected (r : Finset ℕ) (n w m d : ℕ) : Prop :=
  ∃ b : ℕ, (∀ acc, b ∈ collect n w m d acc) ∧ ∀ i, b.testBit i = true → i ∈ r

def Tail (r : Finset ℕ) (x n : ℕ) : Prop :=
  ∃ G : Finset ℕ, G.card = n ∧ (∑ a ∈ G, a) ≤ x - 1 ∧
    ∀ a ∈ G, 0 < a ∧ ∃ b ∈ r, b + a ∈ r ∧ b + a ≤ x

def Outcome (r : Finset ℕ) (n x w m d : ℕ) : Prop :=
  (scan n w m d = true → ∃ y ∈ r, w + y ≤ x + 4) ∧
    (r ⊆ bad → Collected r n w m d)

theorem walk {r : Finset ℕ} (hr : IsSidonFinset r)
    (hp : ∀ a ∈ r, 0 < a)
    (n : ℕ) (s : Finset ℕ) (x w m d : ℕ)
    (hc : s.card = n) (hx : x ∈ r)
    (hs : ∀ a ∈ s, a ∈ r ∧ a < x)
    (hw : x ≤ w + 1)
    (hm : ∀ i, m.testBit i = true → x + i ∈ r)
    (hd : ∀ i, d.testBit i = true →
      0 < i ∧ ∃ b ∈ r, x ≤ b ∧ b + i ∈ r) :
    Tail r x n ∧ Outcome r n x w m d := by
  induction n generalizing s x w m d with
  | zero =>
    refine ⟨⟨∅, by simp, by simp, by simp⟩, ?_, ?_⟩
    · intro h
      change ((w - 4) == 0) = true at h
      have hw' : w - 4 = 0 := by simpa using h
      exact ⟨x, hx, by omega⟩
    · intro hsub
      have hbits : ∀ i, (m <<< x).testBit i = true → i ∈ r := by
        intro i hi
        obtain ⟨hle, hb⟩ := shiftedBit hi
        have hh := hm (i - x) hb
        rwa [Nat.add_sub_of_le hle] at hh
      have he : (m <<< x) &&& atlas = m <<< x := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and]
        cases hb : (m <<< x).testBit i with
        | false => rfl
        | true =>
          have ha := (Finset.mem_filter.mp (hsub (hbits i hb))).2
          simp [ha]
      exact ⟨m <<< x, leafCollect_mem w m x (hp x hx) hw he, hbits⟩
  | succ n ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let z := s.max' hne
    have hz : z ∈ s := s.max'_mem hne
    obtain ⟨hzr, hzx⟩ := hs z hz
    have hzp := hp z hzr
    let g := x - z
    have hg : 0 < g := by dsimp [g]; omega
    have he : z + g = x := by dsimp [g]; omega
    have hsc : (s.erase z).card = n := by
      rw [Finset.card_erase_of_mem hz]
      omega
    have hss : ∀ a ∈ s.erase z, a ∈ r ∧ a < z := by
      intro a ha
      obtain ⟨hneq, has⟩ := Finset.mem_erase.mp ha
      have hle : a ≤ z := Finset.le_max' s a has
      exact ⟨(hs a has).1, by omega⟩
    have hf : ∀ i, (m <<< g).testBit i = true →
        x ≤ z + i ∧ z + i ∈ r := by
      intro i hi
      obtain ⟨hle, hb⟩ := shiftedBit hi
      have hh := hm (i - g) hb
      rw [show x + (i - g) = z + i by omega] at hh
      exact ⟨by omega, hh⟩
    have hclear : (m <<< g) &&& d = 0 := by
      apply andZero
      intro i hi hj
      obtain ⟨hi', b, hb, hxb, hbi⟩ := hd i hj
      exact collision hr hzr (hf i hi).2 hb hbi hi' (by omega)
    have hm' : ∀ i, ((m <<< g) ||| 1).testBit i = true →
        z + i ∈ r := by
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · exact (hf i hi).2
      · have := unitBit hi
        simpa [this] using hzr
    have hd' : ∀ i, (d ||| (m <<< g)).testBit i = true →
        0 < i ∧ ∃ b ∈ r, z ≤ b ∧ b + i ∈ r := by
      intro i hi
      rw [Nat.testBit_or, Bool.or_eq_true] at hi
      rcases hi with hi | hi
      · obtain ⟨hi', b, hb, hxb, hbi⟩ := hd i hi
        exact ⟨hi', b, hb, by omega, hbi⟩
      · obtain ⟨hle, hmem⟩ := hf i hi
        exact ⟨by omega, z, hzr, le_rfl, hmem⟩
    obtain ⟨ht, hscan_ih, hcol_ih⟩ := ih (s.erase z) z (w - g)
      ((m <<< g) ||| 1) (d ||| (m <<< g))
      hsc hzr hss (by omega) hm' hd'
    obtain ⟨G, hcard, hsum, hG⟩ := ht
    have hzg : z + g ∈ r := he.symm ▸ hx
    have hnot : g ∉ G := by
      intro hin
      obtain ⟨_, b, hb, hbg, hle⟩ := hG g hin
      exact collision hr hb hbg hzr hzg hg (by omega)
    have hfree : ∀ a ∈ G, 0 < a ∧ d.testBit (a - 0) = false := by
      intro a ha
      obtain ⟨ha', b, hb, hba, hle⟩ := hG a ha
      refine ⟨ha', ?_⟩
      rw [Nat.sub_zero]
      cases hbit : d.testBit a with
      | false => rfl
      | true =>
        obtain ⟨_, c, hc', hxc, hca⟩ := hd a hbit
        exact (collision hr hb hba hc' hca ha' (by omega)).elim
    have hfb := feeBound 9 G 0 n d (by omega) hfree
    simp only [Nat.sub_zero] at hfb
    have hgw : g ≤ w - fee 9 n d := by omega
    refine ⟨⟨insert g G, by simp [hnot, hcard], ?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.sum_insert hnot]
      omega
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact ⟨hg, z, hzr, hzg, by omega⟩
      · obtain ⟨ha', b, hb, hba, hle⟩ := hG a h
        exact ⟨ha', b, hb, hba, by omega⟩
    · intro h
      have hstep := (level n w m d).mp h g hg hgw
      unfold advance at hstep
      have hbeq : (((m <<< g) &&& d) == 0) = true := by simp [hclear]
      rw [hbeq] at hstep
      obtain ⟨y, hy, hyw⟩ := hscan_ih hstep
      exact ⟨y, hy, by omega⟩
    · intro hsub
      obtain ⟨b, hb_mem, hb_bits⟩ := hcol_ih hsub
      exact ⟨b, collect_step n w m d g b hg hgw hclear hb_mem, hb_bits⟩

theorem classify (r : Finset ℕ)
    (hc : r.card = 9) (hr : IsSidonFinset r)
    (hb : ∀ a ∈ r, 0 < a ∧ a ≤ 49) :
    (r ⊆ Finset.Icc 1 45 → 1 ∈ r) ∧ (r ⊆ bad → Encoded r) := by
  have hn : r.Nonempty := Finset.card_pos.mp (by omega)
  let x := r.max' hn
  have hx : x ∈ r := r.max'_mem hn
  have hp : ∀ a ∈ r, 0 < a := fun a ha => (hb a ha).1
  have hs : ∀ a ∈ r.erase x, a ∈ r ∧ a < x := by
    intro a ha
    obtain ⟨hne, har⟩ := Finset.mem_erase.mp ha
    have hle : a ≤ x := Finset.le_max' r a har
    exact ⟨har, by omega⟩
  have hm : ∀ i, (1 : ℕ).testBit i = true → x + i ∈ r := by
    intro i hi
    simpa [unitBit hi] using hx
  have h := walk hr hp 8 (r.erase x) x 48 1 0
    (by rw [Finset.card_erase_of_mem hx]; omega)
    hx hs (by have := (hb x hx).2; omega) hm (by intro i hi; simp at hi)
  obtain ⟨hscan, hcol⟩ := h.2
  refine ⟨?_, ?_⟩
  · intro hsub
    obtain ⟨y, hy, hyw⟩ := hscan checked
    have hle := (Finset.mem_Icc.mp (hsub hx)).2
    have hpos := hp y hy
    have he : y = 1 := by omega
    exact he ▸ hy
  · intro hsub
    obtain ⟨b, hb_mem, hb_bits⟩ := hcol hsub
    exact ⟨b, hb_mem [], hb_bits⟩

/-- Cardinality and positivity specification for the adversarial host `bad`. -/
theorem bad_spec : bad.card = 46 ∧ ∀ a ∈ bad, 0 < a := by
  decide +kernel

theorem excludes (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 45 ∨ A ⊆ bad) :
    ¬ HasDGRIn 2 9 A := by
  rintro ⟨R, hcard, hr, hd⟩
  obtain ⟨r, hrr, s, hss, hne⟩ :=
    Finset.one_lt_card.mp (show 1 < R.card by omega)
  obtain ⟨hra, hrc, hrs⟩ := hr r hrr
  obtain ⟨hsa, hsc, hss'⟩ := hr s hss
  have hbound : ∀ a ∈ A, 0 < a ∧ a ≤ 49 := by
    intro a ha
    rcases hA with h | h
    · have := Finset.mem_Icc.mp (h ha)
      omega
    · have hp := bad_spec.2 a (h ha)
      have hu := Finset.mem_range.mp (Finset.mem_filter.mp (h ha)).1
      omega
  have cr := classify r hrc hrs (fun a ha => hbound a (hra ha))
  have cs := classify s hsc hss' (fun a ha => hbound a (hsa ha))
  have dis := Finset.disjoint_left.mp (hd r hrr s hss hne)
  rcases hA with h | h
  · exact dis (cr.1 (Finset.Subset.trans hra h)) (cs.1 (Finset.Subset.trans hsa h))
  · obtain ⟨b, hb, hbr⟩ := cr.2 (Finset.Subset.trans hra h)
    obtain ⟨c, hc, hcs⟩ := cs.2 (Finset.Subset.trans hsa h)
    exact allInter_spec book intersecting b hb c hc
      (andZero fun i hi hj => dis (hbr i hi) (hcs i hj))

/-- The exact least interval scope for two nine-mark rulers is `46`. -/
theorem scope_2_9 : IsLeastDGRScope 2 9 46 := by
  refine ⟨by decide, intervalWitness, ?_⟩
  intro M _ hM
  apply excludes
  left
  intro a ha
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
  exact Finset.mem_Icc.mpr ⟨hl, by omega⟩

/-- The 46-element host `bad` admits no pair of disjoint nine-mark rulers. -/
theorem obstruction : ¬ HasDGRIn 2 9 bad :=
  excludes bad (Or.inr (Finset.Subset.refl _))

end Certificate

/-- Disproof of the arbitrary-host Disjoint Golomb Rulers Conjecture 1. -/
theorem disjoint_golomb_rulers :
    ¬ (∀ I J : ℕ, 0 < I → 0 < J →
      ∃ N : ℕ, IsLeastDGRScope I J N ∧
        ∀ A : Finset ℕ, (∀ a ∈ A, 0 < a) → A.card = N → HasDGRIn I J A) := by
  intro h
  obtain ⟨N, hN, hu⟩ := h 2 9 (by decide) (by decide)
  have h46 := Certificate.scope_2_9
  have hle : N ≤ 46 := by
    by_contra hn
    exact hN.2.2 46 h46.1 (by omega) h46.2.1
  have hge : 46 ≤ N := by
    by_contra hn
    exact h46.2.2 N hN.1 (by omega) hN.2.1
  have he : N = 46 := by omega
  exact Certificate.obstruction
    (hu Certificate.bad Certificate.bad_spec.2
      (by have := Certificate.bad_spec.1; omega))

end DisjointGolombRulers
