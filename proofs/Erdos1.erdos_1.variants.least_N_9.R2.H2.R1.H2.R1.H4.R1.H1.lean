import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1

/-! Proof of Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H4.R1.H1:
nine-element candidates of exact maximum 160 with all other elements at most 151
have a subset-sum collision.

Reuse: the generic rank/envelope definitions, certified-stage checker, free-mask
search engine, and slice infrastructure are adapted from upstream PR #75236 and
merged sibling Erdos1.erdos_1.variants.least_N_9.R2.H2.R1.H2.R1.H1.R1.H4
(building on Erdos1.erdos_1.variants.least_N_9.R1.H2.R1). All credit for that
machinery goes to its authors.

New here: a gap-aware top-step envelope bound (`bellGap`, `bound_on_subset_gap`)
exploiting that all eight elements of A.erase 160 are at most the second-largest
element b in [143, 151], which tightens per-b lower bounds dramatically and cuts
the total search tree across all b in 143..151 from 153M to 30.7M nodes, allowing
the entire H1 slice to be closed in a single self-contained proof. -/

namespace OMA.SumDistinct9

open Finset

/-- Carrier of a kernel-decided fact. Facts stated as definitions of this type are
checked one after the other, which keeps memory low. -/
structure Holds (p : Prop) : Type where
  out : p

def rank (A : Finset ℕ) (t : ℤ) : ℕ :=
  ∑ S ∈ A.powerset, if ((S.sum id : ℕ) : ℤ) ≤ t then 1 else 0

theorem rank_insert {a : ℕ} {A : Finset ℕ} (ha : a ∉ A) (t : ℤ) :
    rank (insert a A) t = rank A t + rank A (t - a) := by
  unfold rank
  rw [sum_powerset_insert ha]
  congr 1
  refine sum_congr rfl fun s hs ↦ ?_
  rw [sum_insert (fun hh => ha (mem_powerset.mp hs hh)), id_eq, Nat.cast_add]
  change (if (a : ℤ) + ↑(s.sum id : ℕ) ≤ t then _ else _) =
    (if ↑(s.sum id : ℕ) ≤ t - ↑a then _ else _)
  split_ifs <;> omega

theorem rank_mono (A : Finset ℕ) {s t : ℤ} (h : s ≤ t) : rank A s ≤ rank A t := by
  unfold rank
  apply sum_le_sum
  intro S _
  split_ifs <;> omega

theorem rank_le (A : Finset ℕ) (t : ℤ) : rank A t ≤ 2 ^ A.card := by
  unfold rank
  calc
    _ ≤ ∑ _S ∈ A.powerset, 1 := sum_le_sum fun S _ => by split_ifs <;> omega
    _ = _ := by simp

def sums (A : Finset ℕ) := A.powerset.image (fun S => ((S.sum id : ℕ) : ℤ))

theorem rank_count {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N) (t : ℤ) :
    rank A t = ((sums A).filter (· ≤ t)).card := by
  have inj : Set.InjOn (fun S : Finset ℕ => ((S.sum id : ℕ) : ℤ)) (A.powerset : Set _) := by
    intro S hs T ht he
    change ((S.sum id : ℕ) : ℤ) = ((T.sum id : ℕ) : ℤ) at he
    exact congrArg Subtype.val (@h.2 ⟨S, hs⟩ ⟨T, ht⟩ (Int.ofNat_inj.mp he))
  rw [card_filter]
  unfold rank sums
  rw [sum_image inj]

theorem window {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (t : ℤ) (w : ℕ) : rank A (t+w) ≤ rank A t + w := by
  rw [rank_count h, rank_count h]
  let B := sums A
  have hs : B.filter (· ≤ t+w) ⊆ B.filter (· ≤ t) ∪ Ioc t (t+w) := by
    intro x hx
    obtain ⟨hx, hhi⟩ := mem_filter.mp hx
    by_cases hl : x ≤ t
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hl⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  simpa [B] using hh

theorem exists_rank {A : Finset ℕ} {N : ℕ} (h : Erdos1.IsSumDistinctSet A N)
    {m : ℕ} (hm : m ≤ 2 ^ A.card) : ∃ t : ℤ, rank A t = m := by
  have htotal : rank A (A.sum id : ℕ) = 2 ^ A.card := by
    unfold rank
    have he (s : Finset ℕ) (hs : s ∈ A.powerset) : ((s.sum id : ℕ) : ℤ) ≤ (A.sum id : ℕ) := by
      exact_mod_cast sum_le_sum_of_subset (mem_powerset.mp hs)
    rw [sum_congr rfl (fun s hs => if_pos (he s hs))]
    simp
  have hex : ∃ n : ℕ, m ≤ rank A ((n:ℤ)-1) :=
    ⟨A.sum id+1, by simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, htotal] using hm⟩
  let n := Nat.find hex
  have hn : m ≤ rank A ((n:ℤ)-1) := Nat.find_spec hex
  refine ⟨(n:ℤ)-1, le_antisymm ?_ hn⟩
  cases heq : n with
  | zero =>
    unfold rank
    rw [sum_eq_zero (fun S _ => if_neg (by omega : ¬ ((S.sum id : ℕ) : ℤ) ≤ (0:ℕ)-1))]
    omega
  | succ k =>
    have hlt : ¬ m ≤ rank A ((k:ℤ)-1) := Nat.find_min hex (by change k < n; omega)
    have hw := window h ((k:ℤ)-1) 1
    simp only [Nat.cast_one, sub_add_cancel] at hw
    simpa [heq] using (show rank A (k:ℤ) ≤ m by omega)

def row : ℕ → ℕ
  | 0 => 0x400
  | 1 => 0x200800
  | 2 => 0x40100400c00
  | 3 => 0x8020080200701c0601000
  | 4 => 0x10040100401003c0f03c0e0380d02c0b0280801400
  | 5 => 0x2008020080200801f07c1f07c1e0781e0741d0701a0681a06419060160581504c100400f0340a01800
  | 6 => 0x401004010040100400fc3f0fc3f0fc3e0f83e0f83d0f43d0f03c0ec390e4390e4380e0380dc370d8340d0340cc330c8300c02f0b42a0a82a0a4290a0260982508c200801f0741a05816054130400c01c00
  | 7 => 0x802008020080200802007f1fc7f1fc7f1fc7e1f87e1f87e1f47d1f47d1f07c1f07b1ec7a1e0781e0781e0771dc771dc761d8761d4751d0721c8721c8711c4711c0701bc6d1b46d1b06c1ac691a4681986318c6318c6218862184611805e1785e1745d1705a1685915c541505414c53148501404f1344a1284911c44100401003f0fc3e0f03c0ec390d8360d4330c02c0b02b0a4260881d0741c0681704c0e02000
  | 8 => 0x100401004010040100401003fcff3fcff3fcff3fcfe3f8fe3f8fe3f8fd3f4fd3f4fd3f0fc3f0fc3ecfb3ecfa3e8f93dcf73dcf73dcf73d8f63d8f63d8f53d4f53d4f43d0f43ccf33c8f03c0f03c0f03bcef3bcef3b8ee3b8ed3b4ec3a8ea3a8ea3a4e93a4e83a0e7394e5394e4390e3384e1380de36cdb36cdb36cda368da368d9364d9360d835cd5354d5354d4350d434cd3348d0340d033ccf338cc330cb324c6318c6318c5314c5310c430cc1304c1300c02fcbd2f4bc2e8b72dcb72d8b62d4b32ccb22c0ad2b4ac2a8a728ca328ca3288a2288a1284a02789e2789d2749c2689a26497250942509324c922409023c8d2288a2248721080200801fc7f1f87c1f07b1e4761d8751cc701b06c1ac69198621745d1745c1705b164591605614c53148501344912448118430fc3a0e8390dc340c02b094250902207c1b0581002400
  | _ => 0

def expand (n m : ℕ) := ((row n) >>> (10*m)) % 1024

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh : p n = true ∧ every p n = true := by simpa only [every, Bool.and_eq_true] using h
    by_cases he : i=n
    · simpa [he] using hh.1
    · exact ih hh.2 (by omega)

theorem every_intro {p : ℕ → Bool} {n : ℕ} (h : ∀ i, i < n → p i = true) :
    every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [every,Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n),ih fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- The same test on the block lo, lo+1, ..., lo+n-1. -/
def everyFrom (p : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => p (lo+n) && everyFrom p lo n

theorem every_zero (p : ℕ → Bool) : every p 0 = true := rfl

theorem every_append {p : ℕ → Bool} {a n : ℕ} (c : ℕ) (h1 : every p a = true)
    (h2 : everyFrom p a n = true) (hc : a+n = c) : every p c = true := by
  subst hc
  induction n with
  | zero => exact h1
  | succ n ih =>
    have hh : p (a+n) = true ∧ everyFrom p a n = true := by
      simpa only [everyFrom,Bool.and_eq_true] using h2
    change every p (a+n+1) = true
    simp only [every,Bool.and_eq_true]
    exact ⟨hh.1,ih hh.2⟩

def rowCheck (n : ℕ) : Bool :=
  every (fun i => every (fun j => decide
    (expand (n+1) (i+j) ≤ expand n i + max i (expand n j))) (i+1)) (2^n+1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem rowsChecked : every rowCheck 8 = true := by decide +kernel

theorem step_table (n : Fin 8) (i j : Fin (2^n.val+1)) (h : j ≤ i) :
    expand (n.val+1) (i.val+j.val) ≤ expand n.val i.val + max i.val (expand n.val j.val) := by
  have hx := every_spec rowsChecked n.isLt
  exact of_decide_eq_true (every_spec (every_spec (p := fun i => _) (show
    every _ (2^n.val+1) = true from hx) i.isLt) (Nat.lt_succ_of_le h))

theorem growth (A : Finset ℕ) (w : ℕ) (hw : ∀ x ∈ A, x ≤ w)
    (h8 : A.card ≤ 8) (t : ℤ) : expand A.card (rank A t) ≤ rank A (t+w) := by
  induction A using Finset.induction_on generalizing t with
  | empty =>
    simp only [rank, powerset_empty, sum_singleton, sum_empty, Nat.cast_zero, card_empty]
    split_ifs <;> first | decide | omega
  | @insert a A ha ih =>
    have hb : ∀ x ∈ A, x ≤ w := fun x hx => hw _ (mem_insert_of_mem hx)
    have haw := hw _ (mem_insert_self a A)
    rw [card_insert_of_notMem ha] at h8 ⊢
    rw [rank_insert ha, rank_insert ha]
    let i := rank A t
    let j := rank A (t-a)
    have ji : j ≤ i := rank_mono A (by omega)
    have hi := rank_le A t
    have hj := rank_le A (t-a)
    have hh := step_table ⟨A.card,by omega⟩ ⟨i, Nat.lt_succ_of_le hi⟩
      ⟨j,Nat.lt_succ_of_le hj⟩ ji
    have hb0 := ih hb (by omega) t
    have hb1 := ih hb (by omega) (t-a)
    have hs := rank_mono A (show t ≤ t + w - a by omega)
    have he : t - a + w = t + w - a := by ring
    rw [he] at hb1
    exact hh.trans (Nat.add_le_add hb0 (max_le hs hb1))


def minFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 512
  | n+1 => min (f (lo+n)) (minFrom f lo n)

theorem minFrom_le (f : ℕ → ℕ) (lo n a : ℕ) (hlo : lo ≤ a) (hi : a < lo+n) :
    minFrom f lo n ≤ f a := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a = lo+n
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih (by omega))

def envelope (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m - m
  | k+1,m,b =>
    let n := r+k
    minFrom (fun j =>
      let i := m-j
      let lo := expand n i-i
      let other := max (i-j) (expand n j-j)
      if lo+other ≤ b then
        minFrom (fun d => envelope r k i d + envelope r k j (b-d)) lo (b-other+1-lo)
      else 512) (m-2^n) (m/2+1-(m-2^n))

theorem envelope_sound (P B : Finset ℕ) (hd : Disjoint P B)
    (r w M : ℕ) (hr : B.card = r) (hr8 : r ≤ 8) (hw : ∀ x ∈ B, x ≤ w) (hwM : w ≤ M)
    (hP : ∀ x ∈ P, x ≤ M) (hsize : (P ∪ B).card ≤ 9) (t : ℤ) (b : ℕ)
    (hwin : rank (P ∪ B) (t+M) ≤ rank (P ∪ B) t+b) :
    envelope r P.card (rank (P ∪ B) t) b + rank (P ∪ B) t ≤ rank (P ∪ B) (t+w) := by
  induction P using Finset.induction_on generalizing b t with
  | empty =>
    simp only [empty_union,card_empty,envelope] at *
    have hh := growth B w hw (by omega) t
    rw [hr] at hh
    have hg := rank_mono B (show t ≤ t+w by omega)
    omega
  | @insert a P ha ih =>
    let U := P ∪ B
    have haB : a ∉ B := fun hx => disjoint_left.mp hd (mem_insert_self _ _) hx
    have haU : a ∉ U := fun hx => (mem_union.mp hx).elim ha haB
    have hdis : Disjoint P B := hd.mono_left (subset_insert _ _)
    have hcard : U.card = r+P.card := by rw [card_union_of_disjoint hdis,hr,Nat.add_comm]
    have hsmall : U.card ≤ 8 := by
      rw [insert_union,card_insert_of_notMem haU] at hsize
      omega
    have hU : ∀ x ∈ U, x ≤ M := by
      intro x hx
      exact (mem_union.mp hx).elim (fun h => hP _ (mem_insert_of_mem h)) (fun h => (hw _ h).trans hwM)
    have haM := hP _ (mem_insert_self _ _)
    let i := rank U t
    let j := rank U (t-a)
    let d := rank U (t+M)-i
    have hji : j ≤ i := rank_mono U (by omega)
    have hi := rank_le U t
    rw [hcard] at hi
    have h0 := growth U M hU hsmall t
    have h1 := growth U M hU hsmall (t-a)
    rw [hcard] at h0 h1
    have g0 := rank_mono U (show t ≤ t+M by omega)
    have g1 := rank_mono U (show t ≤ t+M-a by omega)
    have eqShift (z : ℕ) : t-a+z = t+z-a := by ring
    rw [eqShift] at h1
    rw [insert_union,rank_insert haU,rank_insert haU] at hwin
    change rank U (t+M) + rank U (t+M-a) ≤ i+j+b at hwin
    change expand (r+P.card) i ≤ rank U (t+M) at h0
    change expand (r+P.card) j ≤ rank U (t+M-a) at h1
    change i ≤ rank U (t+M) at g0
    change i ≤ rank U (t+M-a) at g1
    let L := expand (r+P.card) i-i
    let K := max (i-j) (expand (r+P.card) j-j)
    have hdlo : L ≤ d := by dsimp [L,d]; omega
    have hdhi : d+K ≤ b := by dsimp [d,K]; omega
    have e0 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) t d (by
      change rank U (t+M) ≤ i+d; dsimp [d]; omega)
    have e1 := ih hdis (fun x hx => hP _ (mem_insert_of_mem hx)) (hsmall.trans (by decide)) (t-a) (b-d) (by
      rw [eqShift]; change rank U (t+M-a) ≤ j+(b-d); dsimp [d]; omega)
    rw [eqShift] at e1
    rw [insert_union,rank_insert haU,rank_insert haU,card_insert_of_notMem ha]
    change envelope r (P.card+1) (i+j) b + (i+j) ≤ rank U (t+w) + rank U (t+w-a)
    unfold envelope
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L+K ≤ b then minFrom _ L (b-K+1-L) else 512) + (i+j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    change envelope r P.card i d + i ≤ rank U (t+w) at e0
    change envelope r P.card j (b-d) + j ≤ rank U (t+w-a) at e1
    omega


def bell (n m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m-j
    let lo := expand n i-i
    let other := max (i-j) (expand n j-j)
    if lo+other ≤ b then minFrom (fun d => f i d + f j (b-d)) lo (b-other+1-lo)
    else 512) (m-2^n) (m/2+1-(m-2^n))

theorem minFrom_mono (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) (a l : ℕ) :
    minFrom f a l ≤ minFrom g a l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact min_le_min (h _) ih

theorem bell_mono (n m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bell n m b f ≤ bell n m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

def digit (x i : ℕ) := (x >>> (8*i)) % 256

def stageRow (s : ℕ × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m < s.1 then 0 else (s.2.2.2 >>> (s.2.2.1*(m-s.1))) % (1 <<< s.2.2.1)

def lookup (s : ℕ × ℕ × ℕ × ℕ) (m b : ℕ) : ℕ :=
  let v := stageRow s m
  let lo := digit v 0
  if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0

def verifyStage (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Bool :=
  every (fun m =>
    let v := stageRow s m
    every (fun j =>
      let z := digit v (2+j)
      if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)) s.2.1

/-- One row of verifyStage, so that a stage can be checked in blocks of rows. -/
def rowOK (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (m : ℕ) : Bool :=
  let v := stageRow s m
  every (fun j =>
    let z := digit v (2+j)
    if z == 0 then true else decide (z ≤ f m (digit v 0+j))) (digit v 1)

theorem verifyStage_of_rows (s : ℕ × ℕ × ℕ × ℕ) (f : ℕ → ℕ → ℕ) (n : ℕ)
    (hn : s.2.1 = n) (h : every (rowOK s f) n = true) : verifyStage s f = true := by
  subst hn
  exact h

theorem lookup_le {s : ℕ × ℕ × ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (h : verifyStage s f = true) (m b : ℕ) : lookup s m b ≤ f m b := by
  let v := stageRow s m
  let lo := digit v 0
  unfold lookup
  change (if m < s.2.1 ∧ lo ≤ b ∧ b < lo + digit v 1 then digit v (2+(b-lo)) else 0) ≤ _
  split_ifs with hb
  · have row := every_spec (p := fun m => _) (show every _ s.2.1 = true from h) hb.1
    change every (fun j => if digit v (2+j) == 0 then true else
      decide (digit v (2+j) ≤ f m (lo+j))) (digit v 1) = true at row
    have cell := every_spec row (i := b-lo) (by omega)
    by_cases hz : digit v (2+(b-lo))=0
    · rw [hz]; omega
    · simp only [beq_iff_eq,if_neg hz,decide_eq_true_eq] at cell
      rwa [show lo+(b-lo)=b by omega] at cell
  · omega


def certified (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,m,_ => expand r m-m
  | k+1,m,b => lookup (st r (k+1)) m b

def verifiedLayers (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ) :=
  every (fun k => verifyStage (st r (k+1))
    (fun m b => bell (r+k) m b (certified st r k))) 8

/-- The layers can be checked one stage at a time (smaller kernel computations). -/
theorem verifiedLayers_intro (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r : ℕ)
    (h : ∀ k, k < 8 → verifyStage (st r (k+1))
      (fun m b => bell (r+k) m b (certified st r k)) = true) :
    verifiedLayers st r = true := every_intro h

theorem certified_le (st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (r k m b : ℕ) (hk : k ≤ 8)
    (h : verifiedLayers st r = true) :
    certified st r k m b ≤ envelope r k m b := by
  induction k generalizing m b with
  | zero => exact le_rfl
  | succ k ih =>
    have hrow := every_spec (p := fun k => _) (show every _ 8 = true from h) (i := k) (by omega)
    exact (lookup_le hrow m b).trans (bell_mono _ _ _ fun i d => ih i d (by omega))

/-- Lower bound on the maximum of an r-element subset, from the certified envelope. -/
theorem bound_on_subset {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N : ℕ}
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → bound r ≤ certified st r (9-r) (cut r) N)
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N)
    (hc : A.card = 9) (hB : B ⊆ A) (hne : B.Nonempty) (h8 : B.card ≤ 8) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hr8 : r ≤ 8 := h8
  have hm : cut r ≤ 512 := hcut r hr hr8
  obtain ⟨t,ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let P := A \ B
  have hU : P ∪ B = A := sdiff_union_of_subset hB
  have hp : P.card = 9-r := by rw [card_sdiff_of_subset hB,hc]
  let w := B.max' hne
  have hwM := (mem_Icc.mp (h.1 (hB (max'_mem B hne)))).2
  have hh := envelope_sound P B disjoint_sdiff_self_left r w N rfl h8
    (fun x hx => le_max' B x hx) hwM
    (fun _ hx => (mem_Icc.mp (h.1 (mem_sdiff.mp hx).1)).2) (by rw [hU,hc]) t N
    (by rw [hU]; exact window h _ _)
  rw [hU,hp,ht] at hh
  have hwidth := window h t w
  rw [ht] at hwidth
  have hb := (hcert r hr hr8).trans (certified_le st _ _ _ _ (by omega) (hv r hr hr8))
  change bound r ≤ w
  omega


/- Fast search engine: free masks, raw kernel-accelerated Nat operations, and
continuation-passing descent written with Nat.rec. -/

/-- Mask of the empty prefix: every offset in [-1450, 1450] is free except 0. -/
def FZ (c : Nat) : Nat := Nat.sub (Nat.sub (Nat.pow 2 (2*c+1)) 1) (Nat.pow 2 c)

def F0 : Nat := FZ 1450

/-- Add the element a, given as p = 2^a. -/
def fcommon (F p : Nat) : Nat := Nat.land (Nat.land F (Nat.mul F p)) (Nat.div F p)

/-- Candidates x with l = 2^lo ≤ 2^x < p = 2^hi that are free in F. -/
def fopts (l p F : Nat) : Nat := Nat.land (Nat.shiftRight F 1450) (Nat.sub p l)

/-- Existential over the set bits of bits, lowest first, in continuation-passing style. -/
noncomputable def pickK (q : Nat → Bool → Bool) (fuel bits : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool)
    (fun bits => Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits)
    (fun _ ih bits => Nat.rec (motive := fun _ => Bool) k
        (fun m _ => q (Nat.sub bits (Nat.land bits m)) (ih (Nat.land bits m))) bits) fuel bits

noncomputable def k1 (l1 p F : Nat) (k : Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts l1 p F)

noncomputable def levelK (nxt : Nat → Nat → Bool → Bool) (l p F : Nat) (k : Bool) : Bool :=
  pickK (fun q k' => nxt q (fcommon F q) k') 160 (fopts l p F) k

noncomputable def k2 (l1 l2 : Nat) := levelK (k1 l1) l2
noncomputable def k3 (l1 l2 l3 : Nat) := levelK (k2 l1 l2) l3
noncomputable def k4 (l1 l2 l3 l4 : Nat) := levelK (k3 l1 l2 l3) l4
noncomputable def k5 (l1 l2 l3 l4 l5 : Nat) := levelK (k4 l1 l2 l3 l4) l5
noncomputable def k6 (l1 l2 l3 l4 l5 l6 : Nat) := levelK (k5 l1 l2 l3 l4 l5) l6
noncomputable def k7 (l1 l2 l3 l4 l5 l6 l7 : Nat) := levelK (k6 l1 l2 l3 l4 l5 l6) l7
noncomputable def k8 (l1 l2 l3 l4 l5 l6 l7 l8 : Nat) := levelK (k7 l1 l2 l3 l4 l5 l6 l7) l8

theorem pickK_zero (q : Nat → Bool → Bool) (bits : Nat) (k : Bool) :
    pickK q 0 bits k = Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) bits := rfl

theorem pickK_succ_zero (q : Nat → Bool → Bool) (n : Nat) (k : Bool) :
    pickK q (n+1) 0 k = k := rfl

theorem pickK_succ_succ (q : Nat → Bool → Bool) (n m : Nat) (k : Bool) :
    pickK q (n+1) (m+1) k =
      q ((m+1) - ((m+1) &&& m)) (pickK q n ((m+1) &&& m) k) := rfl

/-- Clearing the lowest set bit keeps every other set bit. -/
theorem low_bit (b : ℕ) : ∀ i, (b+1).testBit i = true →
    ((b+1) &&& b).testBit i = true ∨ (b+1) - ((b+1) &&& b) = 2^i := by
  induction b using Nat.strongRecOn with
  | _ b ih =>
    intro i hi
    rcases Nat.even_or_odd' b with ⟨h,hb | hb⟩
    · -- b+1 = 2h+1 is odd
      have e : (b+1) &&& b = b := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,show (b+1)/2 = b/2 by omega]
          simp
      rw [e]
      cases i with
      | zero => right; simp
      | succ i =>
        left
        rw [Nat.testBit_succ] at hi ⊢
        rwa [show (b+1)/2 = b/2 by omega] at hi
    · -- b+1 = 2(h+1) is even
      have e : (b+1) &&& b = 2 * ((h+1) &&& h) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [Nat.testBit_and]
        cases j with
        | zero => simp [Nat.testBit_zero]; omega
        | succ j =>
          rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,
            show (b+1)/2 = h+1 by omega,show b/2 = h by omega,
            show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega,Nat.testBit_and]
      rw [e]
      cases i with
      | zero => simp [Nat.testBit_zero] at hi; omega
      | succ i =>
        rw [Nat.testBit_succ,show (b+1)/2 = h+1 by omega] at hi
        rcases ih h (by omega) i hi with h1 | h1
        · left
          rw [Nat.testBit_succ,show 2 * ((h+1) &&& h) / 2 = (h+1) &&& h by omega]
          exact h1
        · right
          rw [pow_succ]
          omega

theorem pickK_true {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) :
    ∀ fuel bits, pickK q fuel bits true = true := by
  intro fuel
  induction fuel with
  | zero => intro bits; cases bits <;> rfl
  | succ n ih =>
    intro bits
    cases bits with
    | zero => rfl
    | succ m => rw [pickK_succ_succ,ih]; exact hq _

theorem pickK_complete {q : Nat → Bool → Bool} (hq : ∀ p, q p true = true) {i : ℕ}
    (hi : ∀ k, q (2^i) k = true) :
    ∀ fuel bits k, bits.testBit i = true → pickK q fuel bits k = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m => rfl
  | succ n ih =>
    intro bits k hb
    cases bits with
    | zero => simp at hb
    | succ m =>
      rw [pickK_succ_succ]
      rcases low_bit m i hb with h | h
      · rw [ih _ k h]; exact hq _
      · rw [h]; exact hi _

/-- A clear bit n of the free mask F of P, inside the window, is a signed difference of
two subset sums of P (shifted by the centre 1450). -/
def FreeSound (P : Finset ℕ) (F : ℕ) : Prop :=
  ∀ n, P.sum id ≤ n → n + P.sum id ≤ 2900 → F.testBit n = false →
    ∃ S ⊆ P, ∃ T ⊆ P, n + T.sum id = 1450 + S.sum id

theorem FZ_bit (c n : ℕ) (hn : n ≤ 2*c) (hb : (FZ c).testBit n = false) : n = c := by
  have hx : 0 < 2^c := Nat.two_pow_pos c
  have e1 : (2:ℕ)^(2*c+1) = 2^(c+1) * 2^c := by rw [← pow_add]; congr 1; omega
  have e2 : (2:ℕ)^(c+1) = 2 * 2^c := by rw [pow_succ,mul_comm]
  have e : FZ c = 2^(c+1) * (2^c-1) + (2^c-1) := by
    change 2^(2*c+1) - 1 - 2^c = _
    rw [e1,Nat.mul_sub,mul_one]
    have h3 : 2^(c+1) ≤ 2^(c+1) * 2^c := Nat.le_mul_of_pos_right _ hx
    generalize 2^(c+1) * 2^c = y at *
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  have hlt : 2^c-1 < 2^(c+1) := by
    generalize (2:ℕ)^(c+1) = z at *
    generalize (2:ℕ)^c = x at *
    omega
  rw [e,Nat.testBit_two_pow_mul_add _ hlt] at hb
  split_ifs at hb with h
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega
  · simp only [Nat.testBit_two_pow_sub_one,decide_eq_false_iff_not] at hb; omega

theorem free_empty : FreeSound ∅ F0 := by
  intro n _ hn hb
  simp only [sum_empty,Nat.add_zero] at hn
  have h := FZ_bit 1450 n (by omega) hb
  refine ⟨∅,Subset.rfl,∅,Subset.rfl,?_⟩
  simp only [sum_empty,Nat.add_zero]
  omega

theorem fcommon_bit (F a n : ℕ) : (fcommon F (2^a)).testBit n =
    (F.testBit n && (decide (a ≤ n) && F.testBit (n-a)) && F.testBit (a+n)) := by
  have e : fcommon F (2^a) = F &&& (F <<< a) &&& (F >>> a) := by
    rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; rfl
  rw [e]
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,ge_iff_le]

theorem free_insert {P : Finset ℕ} {F a : ℕ} (h : FreeSound P F) (ha : a ∉ P) :
    FreeSound (insert a P) (fcommon F (2^a)) := by
  intro n h1 h2 hb
  have hs : (insert a P).sum id = a + P.sum id := sum_insert ha
  rw [hs] at h1 h2
  rw [fcommon_bit] at hb
  have hle : a ≤ n := by omega
  simp only [hle,decide_true,Bool.true_and,Bool.and_eq_false_iff] at hb
  rcases hb with (hb | hb) | hb
  · obtain ⟨S,hS,T,hT,he⟩ := h n (by omega) (by omega) hb
    exact ⟨S,hS.trans (subset_insert _ _),T,hT.trans (subset_insert _ _),he⟩
  · obtain ⟨S,hS,T,hT,he⟩ := h (n-a) (by omega) (by omega) hb
    refine ⟨insert a S,insert_subset_insert _ hS,T,hT.trans (subset_insert _ _),?_⟩
    have hs' : (insert a S).sum id = a + S.sum id := sum_insert (fun hx => ha (hS hx))
    rw [hs']
    omega
  · obtain ⟨S,hS,T,hT,he⟩ := h (a+n) (by omega) (by omega) hb
    refine ⟨S,hS.trans (subset_insert _ _),insert a T,insert_subset_insert _ hT,?_⟩
    have hs' : (insert a T).sum id = a + T.sum id := sum_insert (fun hx => ha (hT hx))
    rw [hs']
    omega

theorem fopts_bit {lo hi F x : ℕ} (h1 : lo ≤ x) (h2 : x < hi)
    (hf : F.testBit (1450+x) = true) : (fopts (2^lo) (2^hi) F).testBit x = true := by
  have e : fopts (2^lo) (2^hi) F = (F >>> 1450) &&& (2^hi - 2^lo) := rfl
  have e2 : 2^hi - 2^lo = 2^lo * (2^(hi-lo) - 1) := by
    rw [Nat.mul_sub,mul_one,← pow_add]
    congr 2
    omega
  rw [e,e2,Nat.testBit_and,Nat.testBit_shiftRight,hf,Nat.testBit_two_pow_mul]
  simp only [Nat.testBit_two_pow_sub_one,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- The standing assumptions: A is a nine-element set with distinct subset sums inside
[1,N], N ≤ 160, and bd r bounds the largest of any r elements from below. -/
def Ctx (A : Finset ℕ) (N : ℕ) (bd : ℕ → ℕ) : Prop :=
  Erdos1.IsSumDistinctSet A N ∧ A.card = 9 ∧ N ≤ 160 ∧
    ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 → bd B.card ≤ B.max' hne

theorem free_allowed {A P : Finset ℕ} {N F x : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
    (hP : P ⊆ A) (hF : FreeSound P F) (hxP : x ∉ P) (hxA : x ∈ A) :
    F.testBit (1450+x) = true := by
  obtain ⟨h,hc,hN,_⟩ := c
  have hsum : (insert x P).sum id ≤ 1440 := by
    have hsub : insert x P ⊆ A := insert_subset_iff.mpr ⟨hxA,hP⟩
    have h1 : (insert x P).sum id ≤ A.sum id := sum_le_sum_of_subset hsub
    have h2 : A.sum id ≤ A.card • N :=
      sum_le_card_nsmul A id N fun y hy => (mem_Icc.mp (h.1 hy)).2
    rw [hc,smul_eq_mul] at h2
    omega
  have hs : (insert x P).sum id = x + P.sum id := sum_insert hxP
  rw [hs] at hsum
  by_contra hb
  obtain ⟨S,hS,T,hT,he⟩ := hF (1450+x) (by omega) (by omega) (by simpa using hb)
  have hT' : insert x T ⊆ A := insert_subset_iff.mpr ⟨hxA,hT.trans hP⟩
  have hSum : S.sum id = (insert x T).sum id := by
    have hs' : (insert x T).sum id = x + T.sum id := sum_insert (fun hx => hxP (hT hx))
    rw [hs']
    omega
  have eqST := congrArg Subtype.val (@h.2 ⟨S,mem_powerset.mpr (hS.trans hP)⟩
    ⟨insert x T,mem_powerset.mpr hT'⟩ hSum)
  change S = insert x T at eqST
  exact hxP (hS (eqST.symm ▸ mem_insert_self x T))

/-- Search state: j further elements of A, all below hi, remain to be chosen, and F is a
sound free mask of the chosen ones. -/
def St (A : Finset ℕ) (j hi F : ℕ) : Prop :=
  ∃ B P : Finset ℕ, B.card = j ∧ B ⊆ A ∧ P ⊆ A ∧ Disjoint B P ∧ FreeSound P F ∧
    ∀ x ∈ B, x < hi

theorem st_step {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j hi F : ℕ}
    (hj : j+1 ≤ 8) (h : St A (j+1) hi F) :
    ∃ a, bd (j+1) ≤ a ∧ a < hi ∧ F.testBit (1450+a) = true ∧
      St A j a (fcommon F (Nat.pow 2 a)) := by
  obtain ⟨B,P,hk,hB,hP,hdis,hF,hhi⟩ := h
  have hne : B.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem B hne
  have haP : B.max' hne ∉ P := disjoint_left.mp hdis ha
  have hl := c.2.2.2 B hB hne (by omega)
  rw [hk] at hl
  refine ⟨B.max' hne,hl,hhi _ ha,free_allowed c hP hF haP (hB ha),
    B.erase (B.max' hne),insert (B.max' hne) P,?_,(erase_subset _ _).trans hB,
    insert_subset_iff.mpr ⟨hB ha,hP⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hk]; rfl
  · refine disjoint_left.mpr fun x hx hp => ?_
    exact (mem_insert.mp hp).elim (mem_erase.mp hx).1
      (disjoint_left.mp hdis (mem_of_mem_erase hx))
  · intro x hx
    exact lt_of_le_of_ne (le_max' B x (mem_of_mem_erase hx)) (mem_erase.mp hx).1

def Complete (A : Finset ℕ) (j : ℕ) (nxt : Nat → Nat → Bool → Bool) : Prop :=
  ∀ hi F, St A j hi F → ∀ k, nxt (Nat.pow 2 hi) F k = true

def Mono (nxt : Nat → Nat → Bool → Bool) : Prop := ∀ p F, nxt p F true = true

theorem level_mono {nxt : Nat → Nat → Bool → Bool} (hm : Mono nxt) (l : ℕ) :
    Mono (levelK nxt l) := fun _ F => pickK_true (fun q => hm q (fcommon F q)) _ _

/-- A chunk: the next element a lies in [lo,hi). -/
theorem range_true {A : Finset ℕ} {j : ℕ} {nxt : Nat → Nat → Bool → Bool}
    (hc : Complete A j nxt) (hm : Mono nxt) {lo hi a F : ℕ} (h1 : lo ≤ a) (h2 : a < hi)
    (hf : F.testBit (1450+a) = true) (hst : St A j a (fcommon F (Nat.pow 2 a))) (k : Bool) :
    levelK nxt (Nat.pow 2 lo) (Nat.pow 2 hi) F k = true :=
  pickK_complete (q := fun q k' => nxt q (fcommon F q) k') (fun q => hm q (fcommon F q))
    (fun k' => hc a _ hst k') _ _ _ (fopts_bit h1 h2 hf)

theorem level_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) {j : ℕ}
    (hj : j+1 ≤ 8) {nxt : Nat → Nat → Bool → Bool} (hc : Complete A j nxt) (hm : Mono nxt) :
    Complete A (j+1) (levelK nxt (Nat.pow 2 (bd (j+1)))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c hj h
  exact range_true hc hm h1 h2 hf hst k

theorem k1_mono (l : ℕ) : Mono (k1 l) := by
  intro p F
  unfold k1
  cases fopts l p F <;> rfl

theorem k1_complete {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) :
    Complete A 1 (k1 (Nat.pow 2 (bd 1))) := by
  intro hi F h k
  obtain ⟨a,h1,h2,hf,_⟩ := st_step c (by decide) h
  have hb := fopts_bit h1 h2 hf
  change (fopts (2^(bd 1)) (2^hi) F).testBit a = true at hb
  change Nat.rec (motive := fun _ => Bool) k (fun _ _ => true) (fopts (2^(bd 1)) (2^hi) F) = true
  cases he : fopts (2^(bd 1)) (2^hi) F with
  | zero => rw [he] at hb; simp at hb
  | succ m => rfl

theorem st_start {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd) (hN : N ∈ A) :
    St A 8 N (fcommon F0 (Nat.pow 2 N)) := by
  refine ⟨A.erase N,{N},?_,erase_subset _ _,singleton_subset_iff.mpr hN,?_,?_,?_⟩
  · rw [card_erase_of_mem hN,c.2.1]
  · simp
  · exact free_insert free_empty (notMem_empty _)
  · intro x hx
    exact lt_of_le_of_ne (mem_Icc.mp (c.1.1 (mem_of_mem_erase hx))).2 (mem_erase.mp hx).1

theorem k2_mono (l1 l2 : ℕ) : Mono (k2 l1 l2) := level_mono (k1_mono l1) l2
theorem k3_mono (l1 l2 l3 : ℕ) : Mono (k3 l1 l2 l3) := level_mono (k2_mono l1 l2) l3
theorem k4_mono (l1 l2 l3 l4 : ℕ) : Mono (k4 l1 l2 l3 l4) := level_mono (k3_mono l1 l2 l3) l4
theorem k5_mono (l1 l2 l3 l4 l5 : ℕ) : Mono (k5 l1 l2 l3 l4 l5) :=
  level_mono (k4_mono l1 l2 l3 l4) l5
theorem k6_mono (l1 l2 l3 l4 l5 l6 : ℕ) : Mono (k6 l1 l2 l3 l4 l5 l6) :=
  level_mono (k5_mono l1 l2 l3 l4 l5) l6
theorem k7_mono (l1 l2 l3 l4 l5 l6 l7 : ℕ) : Mono (k7 l1 l2 l3 l4 l5 l6 l7) :=
  level_mono (k6_mono l1 l2 l3 l4 l5 l6) l7

section
variable {A : Finset ℕ} {N : ℕ} {bd : ℕ → ℕ} (c : Ctx A N bd)
include c

theorem k2_complete : Complete A 2 (k2 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))) :=
  level_complete c (by decide) (k1_complete c) (k1_mono _)
theorem k3_complete :
    Complete A 3 (k3 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2)) (Nat.pow 2 (bd 3))) :=
  level_complete c (by decide) (k2_complete c) (k2_mono _ _)
theorem k4_complete : Complete A 4 (k4 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4))) :=
  level_complete c (by decide) (k3_complete c) (k3_mono _ _ _)
theorem k5_complete : Complete A 5 (k5 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5))) :=
  level_complete c (by decide) (k4_complete c) (k4_mono _ _ _ _)
theorem k6_complete : Complete A 6 (k6 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))) :=
  level_complete c (by decide) (k5_complete c) (k5_mono _ _ _ _ _)
theorem k7_complete : Complete A 7 (k7 (Nat.pow 2 (bd 1)) (Nat.pow 2 (bd 2))
    (Nat.pow 2 (bd 3)) (Nat.pow 2 (bd 4)) (Nat.pow 2 (bd 5)) (Nat.pow 2 (bd 6))
    (Nat.pow 2 (bd 7))) :=
  level_complete c (by decide) (k6_complete c) (k6_mono _ _ _ _ _ _)

end

/-- Glue. cb are the certified envelope bounds, sb the bounds used by the search. sb may
exceed cb at r = 8 up to f8 (a known lower bound for the second largest value b) and at
r = 7 up to f7 (a known lower bound for some element of C). If no search state of the
root exists for any admissible set, the set N, b, C has a subset-sum collision. -/
theorem collision_fast {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (hrej : ∀ A : Finset ℕ, Ctx A N sb → ¬ St A 8 N (fcommon F0 (Nat.pow 2 N)))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x) :
    ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C), S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  exact hrej A c (st_start c hmem)

/-- Slice of the search: second largest value b fixed. If the set N, b, C had distinct
subset sums, its third largest value a (the largest element of C) would be a free
candidate at the node of N and b, and the search state below it would exist. -/
theorem slice_core {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb sb : ℕ → ℕ} {N : ℕ}
    (hN : N ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 8 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 8 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ certified st r (9-r) (cut r) N)
    (f7 f8 : ℕ)
    (hsb : ∀ r, 1 ≤ r → r ≤ 8 → sb r ≤ cb r ∨ (r = 8 ∧ sb r ≤ f8) ∨ (r = 7 ∧ sb r ≤ f7))
    (b : ℕ) (C : Finset ℕ) (hba : b < N) (hC : C.card = 7) (hsub : C ⊆ Finset.Ico 1 b)
    (h8 : f8 ≤ b) (h7 : ∃ x ∈ C, f7 ≤ x)
    (hno : ¬ ∃ S ⊆ insert N (insert b C), ∃ T ⊆ insert N (insert b C),
      S ≠ T ∧ S.sum id = T.sum id) :
    ∃ a, Ctx (insert N (insert b C)) N sb ∧ a ∈ C ∧ (∀ x ∈ C, x ≤ a) ∧ sb 7 ≤ a ∧
      (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)).testBit (1450+a) = true ∧
      St (insert N (insert b C)) 6 a
        (fcommon (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) (Nat.pow 2 a)) := by
  have hlt : ∀ x ∈ C, 1 ≤ x ∧ x < b := fun x hx => mem_Ico.mp (hsub hx)
  have hbC : b ∉ C := fun hx => by have := (hlt b hx).2; omega
  have hNbC : N ∉ insert b C := by
    intro hx
    rcases mem_insert.mp hx with e | hx
    · omega
    · have := (hlt N hx).2; omega
  let A := insert N (insert b C)
  have hc : A.card = 9 := by
    simp only [A,card_insert_of_notMem hNbC,card_insert_of_notMem hbC,hC]
  have hmem : N ∈ A := mem_insert_self _ _
  have hbA : b ∈ A := mem_insert_of_mem (mem_insert_self _ _)
  have hCA : C ⊆ A := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  obtain ⟨x0,hx0,hx0f⟩ := h7
  have hb1 : 1 ≤ b := by have := hlt x0 hx0; omega
  have h : Erdos1.IsSumDistinctSet A N := by
    refine ⟨fun x hx => ?_,?_⟩
    · rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      rcases mem_insert.mp hx with e | hx
      · exact mem_Icc.mpr ⟨by omega,by omega⟩
      · have := hlt x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
      apply Subtype.ext
      by_contra hne
      exact hno ⟨S,mem_powerset.mp hS,T,mem_powerset.mp hT,hne,heq⟩
  have split : ∀ x ∈ A, x = N ∨ x = b ∨ x ∈ C := fun x hx => by
    rcases mem_insert.mp hx with e | hx
    · exact Or.inl e
    · exact Or.inr (mem_insert.mp hx)
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      sb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    have h0 := bound_on_subset hcut hv hcert h hc hB hne hB8
    rcases hsb B.card (card_pos.mpr hne) hB8 with h1 | ⟨hr,h1⟩ | ⟨hr,h1⟩
    · exact h1.trans h0
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; omega
      have hBC : B ⊆ C := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact e
      have := card_le_card hBC
      omega
    · by_cases hNB : N ∈ B
      · have := le_max' B N hNB; have := (hlt x0 hx0).2; omega
      by_cases hbB : b ∈ B
      · have := le_max' B b hbB; have := (hlt x0 hx0).2; omega
      by_cases hxB : x0 ∈ B
      · have := le_max' B x0 hxB; omega
      have hBC : B ⊆ C.erase x0 := fun x hx => by
        rcases split x (hB hx) with e | e | e
        · exact absurd (e ▸ hx) hNB
        · exact absurd (e ▸ hx) hbB
        · exact mem_erase.mpr ⟨fun e' => hxB (e' ▸ hx),e⟩
      have := card_le_card hBC
      rw [card_erase_of_mem hx0] at this
      omega
  have c : Ctx A N sb := ⟨h,hc,hN,hbound⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  have ha := max'_mem C hne
  have hbN : b ∉ ({N} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({N} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA,singleton_subset_iff.mpr hmem⟩
  have hF : FreeSound (insert b ({N} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 N)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have haP : C.max' hne ∉ insert b ({N} : Finset ℕ) := by
    intro hp
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ ha)
    · have := mem_singleton.mp hp; have := (hlt _ ha).2; omega
  have hl := hbound C hCA hne (by omega)
  rw [hC] at hl
  refine ⟨C.max' hne,c,ha,fun x hx => le_max' C x hx,hl,
    free_allowed c hPA hF haP (hCA ha),
    C.erase (C.max' hne),insert (C.max' hne) (insert b {N}),?_,
    (erase_subset _ _).trans hCA,insert_subset_iff.mpr ⟨hCA ha,hPA⟩,?_,free_insert hF haP,?_⟩
  · rw [card_erase_of_mem ha,hC]
  · refine disjoint_left.mpr fun x hx hp => ?_
    have hxC := mem_of_mem_erase hx
    rcases mem_insert.mp hp with e | hp
    · exact (mem_erase.mp hx).1 e
    rcases mem_insert.mp hp with e | hp
    · exact hbC (e ▸ hxC)
    · have := mem_singleton.mp hp; have := (hlt x hxC).2; omega
  · intro x hx
    exact lt_of_le_of_ne (le_max' C x (mem_of_mem_erase hx)) (mem_erase.mp hx).1


/-- Top-step Bellman operator when the 9th element N exceeds the bound W on the other 8 elements
by gap = N - W. -/
def bellGap (n gap m b : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  minFrom (fun j =>
    let i := m - j
    let lo := expand n i - i
    let other := max (i - j - gap) (expand n j - j)
    if lo + other ≤ b then minFrom (fun d => f i d + f j (b - d)) lo (b - other + 1 - lo)
    else 512) (m - 2 ^ n) (m / 2 + 1 - (m - 2 ^ n))

theorem bellGap_mono (n gap m b : ℕ) {f g : ℕ → ℕ → ℕ} (h : ∀ m b, f m b ≤ g m b) :
    bellGap n gap m b f ≤ bellGap n gap m b g := by
  apply minFrom_mono
  intro j
  dsimp only
  split_ifs
  · exact minFrom_mono _ _ (fun d => Nat.add_le_add (h _ _) (h _ _)) _ _
  · exact le_rfl

/-- Gap-aware lower bound on the maximum of an r-element subset B of A.erase N (1 ≤ r ≤ 7)
when all elements of A.erase N are at most W ≤ N. -/
theorem bound_on_subset_gap {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut bound : ℕ → ℕ} {N W : ℕ}
    (hWN : W ≤ N)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → bound r ≤ bellGap 8 (N - W) (cut r) W (certified st r (8 - r)))
    {A B : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N) (hNA : N ∈ A)
    (hW : ∀ y ∈ A.erase N, y ≤ W)
    (hc : A.card = 9) (hB : B ⊆ A) (hNB : N ∉ B) (hne : B.Nonempty) (h7 : B.card ≤ 7) :
    bound B.card ≤ B.max' hne := by
  let r := B.card
  have hr : 1 ≤ r := card_pos.mpr hne
  have hm : cut r ≤ 512 := hcut r hr h7
  let U := A.erase N
  have hBU : B ⊆ U := fun x hx => mem_erase.mpr ⟨fun e => hNB (e ▸ hx), hB hx⟩
  have hUcard : U.card = 8 := by rw [card_erase_of_mem hNA, hc]
  have hNU : N ∉ U := notMem_erase N A
  have hAeq : insert N U = A := insert_erase hNA
  have hU_sd : Erdos1.IsSumDistinctSet U W := by
    refine ⟨fun y hy => mem_Icc.mpr ⟨(mem_Icc.mp (h.1 (mem_of_mem_erase hy))).1, hW y hy⟩, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    have hSA : S ∈ A.powerset := mem_powerset.mpr ((mem_powerset.mp hS).trans (erase_subset _ _))
    have hTA : T ∈ A.powerset := mem_powerset.mpr ((mem_powerset.mp hT).trans (erase_subset _ _))
    have hEq := @h.2 ⟨S, hSA⟩ ⟨T, hTA⟩ heq
    exact Subtype.mk.inj hEq
  let P' := U \ B
  have hPB : P' ∪ B = U := sdiff_union_of_subset hBU
  have hp : P'.card = 8 - r := by rw [card_sdiff_of_subset hBU, hUcard]
  let w := B.max' hne
  have hwW : w ≤ W := hW w (hBU (max'_mem B hne))
  obtain ⟨t, ht⟩ := exists_rank h (m := cut r) (by rw [hc]; exact hm)
  let i := rank U t
  let j := rank U (t - N)
  have ht' : i + j = cut r := by
    rw [← hAeq, rank_insert hNU] at ht
    exact ht
  have hji : j ≤ i := rank_mono U (by omega)
  have hi : i ≤ 2 ^ 8 := by rw [← hUcard]; exact rank_le U t
  have hwin := window h t W
  rw [← hAeq, rank_insert hNU, rank_insert hNU] at hwin
  change rank U (t + W) + rank U (t + W - N) ≤ i + j + W at hwin
  have h0 := growth U W hW (by omega) t
  have h1 := growth U W hW (by omega) (t - N)
  rw [hUcard] at h0 h1
  have eqShift (z : ℕ) : t - (N : ℤ) + (z : ℤ) = t + (z : ℤ) - (N : ℤ) := by ring
  rw [eqShift] at h1
  change expand 8 i ≤ rank U (t + W) at h0
  change expand 8 j ≤ rank U (t + W - N) at h1
  have g0 := rank_mono U (show t ≤ t + W by omega)
  have g1 := rank_mono U (show t - N ≤ t + W - N by omega)
  change i ≤ rank U (t + W) at g0
  change j ≤ rank U (t + W - N) at g1
  have hw_gap := window hU_sd (t + W - N) (N - W)
  have hgap_eq : t + (W : ℤ) - (N : ℤ) + ((N - W : ℕ) : ℤ) = t := by omega
  rw [hgap_eq] at hw_gap
  change i ≤ rank U (t + W - N) + (N - W) at hw_gap
  let d := rank U (t + W) - i
  let L := expand 8 i - i
  let K := max (i - j - (N - W)) (expand 8 j - j)
  have hdlo : L ≤ d := by dsimp [L, d]; omega
  have hdhi : d + K ≤ W := by dsimp [d, K]; omega
  have e0 := envelope_sound P' B disjoint_sdiff_self_left r w W rfl (by omega)
    (fun x hx => le_max' B x hx) hwW (fun x hx => hW x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) t d (by rw [hPB]; change rank U (t + W) ≤ i + d; dsimp [d]; omega)
  have e1 := envelope_sound P' B disjoint_sdiff_self_left r w W rfl (by omega)
    (fun x hx => le_max' B x hx) hwW (fun x hx => hW x (mem_sdiff.mp hx).1)
    (by rw [hPB, hUcard]; decide) (t - N) (W - d)
    (by rw [hPB, eqShift]; change rank U (t + W - N) ≤ j + (W - d); dsimp [d]; omega)
  rw [hPB, hp] at e0 e1
  rw [eqShift] at e1
  change envelope r (8 - r) i d + i ≤ rank U (t + w) at e0
  change envelope r (8 - r) j (W - d) + j ≤ rank U (t + w - N) at e1
  have hbg : bellGap 8 (N - W) (cut r) W (envelope r (8 - r)) + (i + j) ≤
      rank U (t + w) + rank U (t + w - N) := by
    rw [← ht']
    unfold bellGap
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ j (by omega) (by omega)) _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    change (if L + K ≤ W then minFrom _ L (W - K + 1 - L) else 512) + (i + j) ≤ _
    rw [if_pos (by omega)]
    refine Nat.le_trans (Nat.add_le_add_right (minFrom_le _ _ _ d hdlo (by omega)) _) ?_
    omega
  have hwinw := window h t w
  rw [← hAeq, rank_insert hNU, rank_insert hNU] at hwinw
  change rank U (t + w) + rank U (t + w - N) ≤ i + j + w at hwinw
  have hmono : bellGap 8 (N - W) (cut r) W (certified st r (8 - r)) ≤
      bellGap 8 (N - W) (cut r) W (envelope r (8 - r)) :=
    bellGap_mono 8 (N - W) (cut r) W fun m' b' =>
      certified_le st r (8 - r) m' b' (by omega) (hv r hr h7)
  have hb := (hcert r hr h7).trans hmono
  change bound r ≤ w
  omega

/-- Lower bound 143 on the second-largest element when maximum is 160. -/
theorem bell8_160 : 143 ≤ bell 8 178 160 (fun m _ => expand 8 m - m) := by decide +kernel

theorem second_largest_160 (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A)
    (hcard : A.card = 9)
    (hno : ¬ ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id) :
    ∃ b, 143 ≤ b ∧ b < 160 ∧ b ∈ A ∧ ∀ y ∈ A.erase 160, y ≤ b := by
  have hsd : Erdos1.IsSumDistinctSet A 160 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, Finset.mem_powerset.mp hS, T, Finset.mem_powerset.mp hT, hne, heq⟩
  have hc8 : (A.erase 160).card = 8 := by rw [Finset.card_erase_of_mem h160, hcard]
  have hne : (A.erase 160).Nonempty := Finset.card_pos.mp (by omega)
  let B := A.erase 160
  let w := B.max' hne
  have hmem := Finset.max'_mem B hne
  have hmA : w ∈ A := Finset.mem_of_mem_erase hmem
  have hneN : w ≠ 160 := (Finset.mem_erase.mp hmem).1
  have hleN := (Finset.mem_Icc.mp (hA hmA)).2
  obtain ⟨t, ht⟩ := exists_rank hsd (m := 178) (by rw [hcard]; decide)
  have hPB : ({160} : Finset ℕ) ∪ B = A := by
    rw [singleton_union]; exact insert_erase h160
  have hdis : Disjoint ({160} : Finset ℕ) B := by
    simp [B]
  have hh := envelope_sound {160} B hdis 8 w 160 hc8 (by decide)
    (fun x hx => le_max' B x hx) (by omega) (fun x hx => by rw [mem_singleton.mp hx])
    (by rw [hPB, hcard]) t 160 (by rw [hPB]; exact window hsd _ _)
  rw [hPB, card_singleton, ht] at hh
  have hwinw := window hsd t w
  rw [ht] at hwinw
  have h143 : 143 ≤ envelope 8 1 178 160 := bell8_160
  exact ⟨w, by omega, by omega, hmA, fun y hy => Finset.le_max' B y hy⟩

/-- Slice driver directly on A when second-largest element b is fixed (143 ≤ b < 160). -/
theorem slice_fixed_b {st : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ} {cut cb : ℕ → ℕ} {b : ℕ}
    (hb1 : 143 ≤ b) (hb2 : b < 160)
    (hcb8 : cb 8 = 143)
    (hcb_le : ∀ r, 1 ≤ r → r ≤ 8 → cb r ≤ 160)
    (hcut : ∀ r, 1 ≤ r → r ≤ 7 → cut r ≤ 512)
    (hv : ∀ r, 1 ≤ r → r ≤ 7 → verifiedLayers st r = true)
    (hcert : ∀ r, 1 ≤ r → r ≤ 7 → cb r ≤ bellGap 8 (160 - b) (cut r) b (certified st r (8 - r)))
    (hrej : ∀ A : Finset ℕ, Ctx A 160 cb → ¬ St A 7 b (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 b)))
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : b ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ b) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id := by
  by_contra hno
  have hsd : Erdos1.IsSumDistinctSet A 160 := by
    refine ⟨hA, ?_⟩
    rintro ⟨S, hS⟩ ⟨T, hT⟩ heq
    apply Subtype.ext
    by_contra hne
    exact hno ⟨S, Finset.mem_powerset.mp hS, T, Finset.mem_powerset.mp hT, hne, heq⟩
  have hbound : ∀ (B : Finset ℕ), B ⊆ A → ∀ hne : B.Nonempty, B.card ≤ 8 →
      cb B.card ≤ B.max' hne := by
    intro B hB hne hB8
    by_cases h160B : 160 ∈ B
    · exact (hcb_le B.card (card_pos.mpr hne) hB8).trans (le_max' B 160 h160B)
    · by_cases h8 : B.card = 8
      · have hBU : B ⊆ A.erase 160 := fun x hx => mem_erase.mpr ⟨fun e => h160B (e ▸ hx), hB hx⟩
        have hUcard : (A.erase 160).card = 8 := by rw [card_erase_of_mem h160, hcard]
        have hBeq : B = A.erase 160 := eq_of_subset_of_card_le hBU (by omega)
        have hbB : b ∈ B := hBeq ▸ mem_erase.mpr ⟨by omega, hbA⟩
        rw [h8, hcb8]
        exact hb1.trans (le_max' B b hbB)
      · exact bound_on_subset_gap (by omega) hcut hv hcert hsd h160 hmaxb hcard hB h160B hne (by omega)
  have c : Ctx A 160 cb := ⟨hsd, hcard, le_rfl, hbound⟩
  let C := (A.erase 160).erase b
  have hb_er : b ∈ A.erase 160 := mem_erase.mpr ⟨by omega, hbA⟩
  have hCcard : C.card = 7 := by
    change ((A.erase 160).erase b).card = 7
    rw [card_erase_of_mem hb_er, card_erase_of_mem h160, hcard]
  have hCA : C ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
  have hbN : b ∉ ({160} : Finset ℕ) := fun hx => by have := mem_singleton.mp hx; omega
  have hPA : insert b ({160} : Finset ℕ) ⊆ A :=
    insert_subset_iff.mpr ⟨hbA, singleton_subset_iff.mpr h160⟩
  have hF : FreeSound (insert b ({160} : Finset ℕ)) (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 b)) :=
    free_insert (free_insert free_empty (notMem_empty _)) hbN
  have hst : St A 7 b (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 b)) := by
    refine ⟨C, insert b {160}, hCcard, hCA, hPA, ?_, hF, ?_⟩
    · refine disjoint_left.mpr fun x hx hp => ?_
      rcases mem_insert.mp hp with e | hp
      · exact (mem_erase.mp hx).1 e
      · exact (mem_erase.mp (mem_of_mem_erase hx)).1 (mem_singleton.mp hp)
    · intro x hx
      have hxb : x ≠ b := (mem_erase.mp hx).1
      have hxle := hmaxb x (mem_of_mem_erase hx)
      omega
  exact hrej A c hst

namespace St0

def stages : ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 2,1 => (1,8,178,0x101010101010101010101010101010f01000000000000404040808080808080808080808083c0800000000000001010202020202020202020202020e030000000000000000000000000000000000000000c040c00000000000101010101010101010101010101010f0400000000808080808080808080808080808080808441202020202020202020202020202020202020202021503)
  | 2,2 => (1,16,178,0x10101010101010101010a01000000000000000000004080808080808080808082c0800000000000000000102020202020202020202020c0300000000000000000000000000000000000000000000000000000000101010101010101010101010101040f04000000000000404040808080808080808080808083c1400000000000000010202020202020202020202030d0600000000000000000000000000000000000000c10081800000000000000000101010101010101010101040c0700000000000000404040808080808080808080810381c00000000000001020202020202020202020202050e060000000000000000000000000000000000000000c041c00000000000101010101010101010101010101010f0700000000808080808080808080808080808080808441a02020202020202020202020202020202020202021504)
  | 2,3 => (1,32,178,0x101010101010101080100000000000000000000000080808080808080808240800000000000000000000000202020202020202020903000000000000000000000000000000000000000000000000000000000000000000000010101010101010108050000000000000000000000008080808080808081424140000000000000000000000020202020202020203090600000000000000000000000000000000000000010041c000000000000000000000000010101010101010408080000000000000000000000008080808080808081824200000000000000000000000000202020202020306080900000000000000000000000000000000000000c10082800000000000000000001010101010101010104060b0a000000000000000000008080808080808080808102c2c00000000000000010202020202020202020202020d0b00000000000000000000000000000000000001824082800000000000101010101010101010101010104070f0b00000000000000000080808080808080808080814303000000000000000000202020202020202020303030c0c000000000000000000000000000000000000c0c100c3400000000000000000001010101010101010104050b0d00000000000000000080804080808080808081418303000000000000000000202000202020202020203060c0d000000000000000000000000000000000000c0c180c3400000000000001000001010101010101010404060e0c0000000000000000808080808080808081010101c342800000000000000020202020202020202020202050d0b0000000000000000000000000000000000000000c042c00000000000001010101010101010101010101010e0a00000000808080808080804080808080408080808442202020202020200020202020002020202020202021505)
  | 2,4 => (1,59,130,0x804180000000000000000000000020202030600000000000000000000000000010041c000000000000000000010101010505080000000000000000008080808081418240000000000000002020202020203070a0000000000000000000000000102008280000000000010101010101010408090b0000000000008080808080808081824300000000000000202020202020306080d000000000000000000000000c10200c340000000000000101010101010406080e00000000000000808080808080810203c0000000000020202020202020202090f0000000000000000000000000000000000000000000000001010101010107071000000000000080808080808142c38243c000000000002020202020203090c091000000000000000000000000101c280c4400000000000001010101010405080812000000000000000080808081414181c48000000000000000002020303030706130000000000000000000000c0c101c10500000000000000000010101040509061400000000000000000080808080818185400000000000000020202020206090715000000000000000000000101c20301050000000000000000101010405080c0715000000000000000080808081414241c58000000000000010202030303070c081600000000000000000000c0c101c28145c00000000000101010101040407080917000000008080808080808141828302c58000000020202020202020305080a0b1700000000000000000000c0c181820145c00010101010101010104040606060d16804040808080808081010101c34403c520000000202020202020202050b0e0f15000000000000000000000000018240858000000010101010101010104070a0b1600000000000000404080808081420205c00000000000000020202030303060717000000000000000000c0c0c10101018580000000000000000000001040405041700000000000000000000408081418145c0000000000000000020303030607061600000000000000c0c0c1010101c2020500000000000000101010203040508081500000000000000000000408101420145400000000000000000002020505080514000000000000000000c0c0c181820184800000000010101040404060606090a0f0000000000404080808081010101c2840000000000002020202020202020509100000000000000000000000000000c043c0000000000000000000101010101050d00000000000000000000004040408102800000000000000000000000202020306)
  | 2,5 => (6,91,113,0x8011c000000000000000000000305810e800000000000000000000102c08780000000000000002020a121c0a3c00000000000000000005090c031f000000000000000101838505828f8000000000000101c202c40501878000000000202080a0e102028103e000000020202020505060d1109200000000001010181818385878410800000000000c0c101c2c3c501c840000000002020208081018241044000000000202020202060a0f0823000000010101010103048507049180000000000000000101c2030109000000000000000080a0e16200a480000000000000505090e1014062300000000000001818386070903120000000000000000018242838109400000000000000000c10181c084a000000000000000005060a0c0426000000000000000002840405021300000000000000c181820202018940000000000000208080c0c0c0c4c000000000000000204040407052600000000000001010102870a03128000000000000003048546c78148c000000000202020e1a263238104800000000020202050b0e1417082500000000010101018486090a84130000000000000101c28344c581898000000000000000002162228084e000000000000000000050a0d032800000000000000000304858682140000000000000000004101c2c10a40000000000000000040a0e12085200000000000000030507090a0528000000000000000081828385829480000000000000000000c14180ca80000000000000000000008100454000000000000000000000005012b0000000000000000000001838115800000000000000000000183808a8000000000000000000000210045600000000000000000000040a022b000000000000000001038688021500000000000001c20303c405018a00000000000000410181a20280c520000000000000004090c0d11052a00000000000001030485070a0315000000000000000101c20304414ac000000000000060a0e14141c0c560000000001040507080b0f14082a0000000000010183030305078395800000000000c1010102034401cac0000000000080a0e14141a1c0e54000102050508080a0c0e12140b2800010181818303030485070805948000c0c0c1010101c202c38402ca602020406080a0c121218181c1a50010202030707070a0a0c0c0c0c26810182840405050506880b0c8691800040c18182020202c38505c2c900000020808080c0c0c12181e144a0001020202030404070a0b0f0b250000000000008101010284858393000000000000000000000182408980000000000000002080e14180a4a000000000000000002050809042600000000000000008101018402930000000000000000004080808109400000000000000000000000a024600000000000000000000000101240000000000000000000000018092000000000000000000004080c0c8c00000000000000000002080a064200000000000002030306090a061e000000000000000000820282820f800000000000000000000040c087c000000000000000000020404063c00000000000000000002050a031c000000000000008282838404830c80000000000080c0c181818081c600000000000000000000206080636000000000000000000000001011d)
  | 2,6 => (40,134,83,0x88c01248000000080c13191e054800000000000002a3404920000000000000606c092400000009098b8d0d82a40001317181b1f2428074600000282e303848500c8e00000445054688494192000058789098c8f1103a480a0e1012161c20280849010181e2028323c4a1094000283438444868781d2f04858687880a0d8f84a5800000b0d0e11181c064c00000001618262e3c0a9800000284454647c88192c00000587898b8e91032600000000000161b21034d0000000000000383a049a0000000000000006c05380000000000000b8d81270000000000000181c024d00000000000000034029c00000000000005868093800000000090b0e8e82268000014191b1d1d1d064b00000242a323636360c9800000000000006c6c0934000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006c74740d2400000c8d8e8e9295032300000171b1b1b252a064700000000000364a540690000000000000000940524000000000000000d80a48000000000000001b014a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003602960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200a580000000000000002014c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081c300d18000000000000018381238000000000000000501480000000000000061004900000000000000001405240000000000000104812480000000002090f1304480000000000000141e0492000000000000000280524000000000000058801240000000070c13191e05460000000000c1a2832088e00000000c1c283c40151c00000384058788080323000070b0d0f1115150744000000212181a20220c8c00000000014282c301120000000000001840481a500000000000000102024c)
  | 3,1 => (1,16,266,0x10101010101010101010101010101011001000000000000000000000000000000008080808080808080808080808080808400800000000000000000000000000000001030303030303030303030303030303100300000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c40100000000000000000000000000000000303030303040404040404040404040410040000000000000000000000000000000040c0c0c0c10101010101010101010144014000000000000000000000000000000000303030303030303030303030303050f060000000000000000000000000000000000000000000000000000000000010180818000000000000000000000000000001010101010101010101010101010101051107000000000000000000000000000000808080808080808080808080808080818441c000000000000000000000001020303030303030303030303030303030306061406000000000000000000004080c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c581c0000000000000102030304040404040404040404040404040404040404040419070000000080c0c0c101010101010101010101010101010101010101010101010701b030303030303030303030303030303030303030303030303030303030303032004)
  | 3,2 => (1,32,266,0x101010101010101010901000000000000000000000000000000000000000000000080808080808080808240800000000000000000000000000000000000000000000030303030303030303090300000000000000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c2810000000000000000000000000000000000000000003030304040404040404040b0500000000000000000000000000000000000000c0c0c0c1010101010101010143414000000000000000000000000000000000003030303030303030303030303060e06000000000000000000000000000000000000000000000000000000000000018041c00000000000000000000000000000001010101010101010101010101010105100800000000000000000000000000000000808080808080808080808080808082040200000000000000000000000000000000103030303030303030303030303030710090000000000000000000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c10103c28000000000000000000000000000000000303030304040404040404040405090f0a0000000000000000000000000000000000c0c0c0c10101010101010101414183c2c00000000000000000000000000000003030303030303030303030305060609100b000000000000000000000000000000000000000000000000000101818182828182800000000000000000000000000000001010101010101010101010507070707100b0000000000000000000000000000000000008080808080808080808181c1c203830000000000000000000000000000000000002020303030303030303060608090e0c000000000000000000000000000000000000808080c0c0c0c0c0c0c0c0c1c243834000000000000000000000000000000000101020304040404040404040407090f0d0000000000000000000000000000000080c0c0c101010101010101010102028403000000000000000000000000000000003030303030303030303030303030509100d0000000000000000000000000000000000000000000000000000000001010200c3400000000000000000000000000000101010101010101010101010101050509110c0000000000000000000000000040808080808080808080808080808181824244c2800000000000000000000000102030303030303030303030303030303030606140b000000000000000000004080c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c582c00000000000001020303040403030304040404040404030303040404040404190a0000000080c0c0c101008000c0c0c10101010100c0c0c0c10101010101010107023030303030300000303030303030303020202030303030303030303030303032005)
  | 3,3 => (1,64,162,0x101020100000000000000000000000000000000408080c080000000000000000000000000000010303030403000000000000000000000000000040c0c0c0c1410000000000000000000000000010404040404060500000000000000000000000041010101010101c180000000000000000000103030303030303060906000000000000000000000000000000000001c041c000000000000000000010101010101010107090800000000000000000000408080808080808182424000000000000000000030303030303030303090a00000000000000000000c0c0c0c0c0c0c10282428000000000000000000000404040404040509080b00000000000000000000010101010101014182030000000000000000000000303030303030607080d0000000000000000000000000000000181c300c34000000000000000000000101010101050809080e00000000000000000000000080808080820241c3c00000000000000000000030303030307090c080f0000000000000000000000c0c0c0c101024242040000000000000000000030404040405090a0e091000000000000000000000c10141418282c383c243c0000000000000000000003050606090b0b0c081000000000000000000000000101818182828341c4400000000000000000000010105070707070d08120000000000000000004080808181c1c20303c284800000000000000000303030303060608090f0a130000000000000000c0c0c0c0c0c0c0c1c24342c5000000000000303040404040404040407090f0d140000000000c0c0c1010101010101010101028385400000303030303030303030303030303090d101500000000000000000000000000000182830481050000001010101010101010101010105070b1110150000000000808080808080808080808181830385800000000030303030303030303030303090f0e160000000000c0c0c0c0c0c0c0c0c1010102030385c0000000000030304040404040404050509090d170000000000c0c0c10101014141414181838483858000000000303030303030505060606070b0f0e170000000000000000000101018181c1c202c30245c000001010101010101050507070808090f121016808080808080808081818202024303c3c4c4c4c5000000003030303030303060609090c0c10100f1500000000000000c0c0c0c0c0c1c2424243434305800000000000000030404040404080a0a0a0a0b16000000000000000000c10101414142428282c285c000000000000000303030505060608090b0c0b17000000000000000000c0c18181818282830342858000000000000000000010305070707070b0d09170000000000000000404080818181c1c1c2c342c5c000000000000020303030306060608080b0d0c1600000000c0c0c0c0c0c0c0c1c1c20202030383c5000000000000000040404040404070707090d0b15000000000000004040c101010101010182030305400000000000000030303030303030307070b0b1400000000000000000000000001010102020301848010101010101010101010105050509090c0c120f40404040400000808080808080808181824244c42000000000000000202030203030303030606131000000000000000c0c0c0c0c0800000c00040c303c0000000303030302000000000000000202030f0d00808080000000000000000000000080c101048280000000000000000000000000102030303030608)
  | 3,4 => (10,101,162,0xf12021600000000000000000000000000028383c48541454000000000000000000000000060a0b0e0f120616000000000000000000000001818242c2c304c1c5c00000000000000000000040606060a0a0d13081800000000000000000000404141c1c1c1c344824640000000000000000000202060707080c0f1609190000000000000000000000c0c181820243c582068000000000000000000000303030307090d14081b00000000000000000000010101010101c24402070000000000000000000000404040404040b16081c0000000000000000000000c0c0c0c0c0c28442074000000000000000000000000000000000710021e00000000000000000000004040404041c344c2078000000000000000000000202020202060c10081f00000000000000000000c0c0c0c0c0c24343c247c00000000000000000003030304080a0e161c091e000000000000000000000101014142424546c207c000000000000000000000404050606061016082000000000000000000000000001818181c344c18840000000000000000000000060707080c1218072100000000000000000000000141c1c20243c541c88000000000000000000000002060608090e120723000000000000000000000000c0c24282c383c1c8c00000000000000000000000404080a0a0b0c072400000000000000000000010141424243034542090000000000000000000000506060c0d12191e082300000000000000000000000001c2c343c586c189000000000000000000000000000000b0f1217042500000000000000000000000000020343c505414940000000000000000000000000000000e1112032600000000000000000000000000000000048600898000000000000000000000000000003151b1e0425000000000000000000000000000000048606c0c9800000000000000000000000000001213181804260000000000000000000000000101854547484189400000000000000000001040712191d1e2122092300000000000000000000000183058686c787c1c900000000000000000000000030c1317181b1c0725000000000000000000000000824404c5460641c980000000000000000000000080f101315151607260000000000000000000000014303c4050505c1c9c000000000000000000000000070a0f11111706280000000000000000000000010282c404858641ca0000000000000000000000004070b1012131707290000000000000000000000418303440444c6420a4000000000000000000060b0d0e0e1215191c092800000000000000000001c202c30383850587024a40000000000000000010407080a0d0d12161a0a2a0000000000000000004101c2428284050587028a8000000000000000000010408090b0e101117092b00000000000000000000818242c2c3840506024ac000000000000000406060a0a0b0d1114161c0b2a000000000000000141c1c1c1c2830303c445c2cac0000000000020206060707070b0b0c0c0c120d2b00000000c0c0c0c18181820202c2c2c3c54643cab0303030303030307070808080c0e14181a20132800000001010101010101c1c1c24344c54647c3ca400000000000004040404040406080e12141a0c2a0000000000000000c0c0c0c0c0c24343c54742ca800000000000000000000000000060a0c1218052b0000000000000000404040404141c2434344c2cac000000000000000002020206060a0a0e141a0a2a0000000000000000000000c0c0c1c1c1c344c20ac0000000000000000000004040404040a1014082b000000000000000001010141414243434444428a800000000000000040506060a0a0e0e121a1e0b28000000000000000001818181c1c282c2c4c5c28a40000000000000006060707070708081014180b290000000000008141c1c20202024344044505434a0000000020606080809090a0d0e1112151b1e0f26c0c0c1c1c1c1c1c1c1c383c4854606c6c7c7c4c8c0000000000000000010a0b0c121518181c1c0a240000000000000000000042020383c485458642494000000000000000000000000070712121212062500000000000000000000000000000000c24300c9800000000000000000000000000000006090c03260000000000000000000000000000c182428301494000000000000000000000000000003060607042600000000000000000000000000000000c101c0c98000000000000000000000000000001040a0d04250000000000000000000000000041c28343838188c0000000000000000000000000004070a0a0d0524000000000000000000000000004101824282c18900000000000000000000000000206090a0b0c062300000000000000000000410181c2828282c3824840000000000000104050506080a0b0c0c10120c1e00000000000000004040410141c2428242c442c7c0000000000000000000104050606060a0c0e091f0000000000000000004080c0008181c242c3c2878000000000000000000000000000103050406051f)
  | 3,5 => (51,156,163,0x28013f0000000000000000000000000000000444a58067e00000000000000000000000000000787c8ca81100000000000000000000000000000c8e0e8f9302a0800000000000000000000001719191a1e252c074100000000000000000000026282e303234425010840000000000000000000404c505460648098ac2508000000000000000000098a8a8b0e9194159784a08000000000000000000001414171d22252b31084200000000000000000000022222e363e4a526010860000000000000000000000000545c748894b019100000000000000000000000000a8c8e9013990322000000000000000000000000012181a1f262d0645000000000000000000000001c222a323846540e8c00000000000000000000000385058688094b01d18000000000000000000000006890a0a8d909403a38000000000000000000000a0f1214181c1f2608470000000000000000000001e222a3034404e64108c0000000000000000000000000404c546c88b4191c000000000000000000000000000000080b9101a40000000000000000000000000000000001c23024800000000000000000000000000000000000400292000000000000000000000000000000000709409240000000000000000000000000000000f131601a400000000000000000000000000000001b2127034900000000000000000000000000000303c4850089200000000000000000000000000000748c9ca4112000000000000000000000000011121417189a832300000000000000000000000001d21232931350647000000000000000000000000000383c4c5e620a90000000000000000000000000000646c8cacbc15240000000000000000000000000b0c0f13171a8324800000000000000000000000000151b21292f054a000000000000000000000000000242c2c44500a9600000000000000000000000003c4c4c648ca4192c0000000000000000000000000608080a0f1203260000000000000000000000000000000171d27034c000000000000000000000000000000000585e04960000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bc053400000000000000000000000000001418189a82258000000000000000000000000000024293031044c0000000000000000000000000000000000000000000000000000000000000000000000000000cc053400000000000000000000000000000000001600a7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a1e2a06920000000000000000000000000203860707c8019180000000000000000000000000184898c8e0e8323800000000000000000000000000040a16191a0548000000000000000000000000000000616222e0892000000000000000000000000000001838505c112400000000000000000000000000000084888a02250000000000000000000000000000000060e11034b000000000000000000000000000000612181e0896000000000000000000000000000000010202c0d3000000000000000000000000000000183048782260000000000000000000000000000004080e14044b00000000000000000000000000000000a16220698000000000000000000000000000000000183809340000000000000000000000000000000003880126800000000000000000000000000000000000c014e0000000000000000000000000000000001220049c00000000000000000000000000000002854700d3400000000000000000000000000000000050881270000000000000000000000000000000050c12034e000000000000000000000000000000c1a2028089a0000000000000000000000000102c445c686c192c000000000000000000000000000386090b0c82a60000000000000000000000000000209101317054d0000000000000000000000000000c1a242a340a9a00000000000000000000000000014303c4c5c1538000000000000000000000000000385078a8c02a70000000000000000000000003070d11151b1e074d00000000000000000000000020e141e2a30360e9c0000000000000000000000410243c586468682138000000000000000000008306098b0b8d0d8e04a6800000000000000040b12151617181b1c161c0b4b000000000000000000e1c242a2c2c3014222e1498000000000000000183440484c5800002c48542d30000000000001048688088000000004880b0e06a58000000070a0d0000000000050c11171b1e280f4980e000000000000000e1c2a3038404854585e268c00000000000000000102c485c647c80949cac291c00000000000000000005088a0c0a8d90121404a400000000000000000050c0f0b12191c1f242a0a4800000000000000000021000101e2c2c3a404e14920000000000000000000000c38304c5874608c2124000000000000000000000380090000001215842400000000000000000000000000000000000230149)
  | 4,1 => (1,32,195,0x40404040404040404240400000000000000000000000001010101010101010101050100000000000000000000000000003030303030303030309030000000000000000000000000000808080808080808081208000000000000000000000000000101010101010101010241400000000000000000000000002828282828282828282850280000000000000000000000000006060606060606060609060000000000000000000000000000c0c0c0c0c0c0c0c0e120e000000000000000000000000000181c1c1c1c1c1c1c1c24200000000000000000000000030383838383838383840405840000000000000000000000606060606060606060608090c0900000000000000000000c0c0c0e0e0e0e0e0e0e0e0e121a1400000000000000018181818181c1c1c1c1c1c1c2020283c28000000000000000303030303030303030303030404848785800000000000000000404040404040404040407090a0a0e0b0000000000000000000000000000000000a10141414140c140000000000000000404040404040404040418242c2c2c3c2c0000000000000000000101010101010101010385058586860000000000000000000030303030303030303080a0a0c0d0c000000000000000000000000008080808080808101016141a0000000000000000000000010101010101010101024302c34000000000000000000028282828282828282828506060686000000000000000000000060606060606060606060a0a0c0d00000000000000000000c0c0806080c0c0c0c0c0c0c161a1a0000000000000001414000810181c1c1c1c1c1c1c2c2c3c300000000000000001830303838383838383838385050507850000000000000000506060606060606060606060606060f0b0000000000000000a0e0e0e0c0e0c0c0e0e0e0e0e0e0e1e1600000000000101c1c1c1c18181818181c1c1c1c1c1c1c4428000002030303030282828283030303030303030303030a044040404030103010001040404040404040404040404041705)
  | 4,2 => (1,60,146,0x40105000000000000000000000000000001414081800000000000000000000000006060606040600000000000000000000000181818181c141c00000000000000000000070707070708060800000000000000000001c1c1c1c1c1c201c2400000000000000000606060606060609080a00000000000001c1c1c1c1c1c1c1c242828280000000000000007070707070707080b090b00000000000000018181818181818242c24300000000000000004040404040404090a090d000000000000000000000000000202c340c3400000000000000000001010101060b0c070e0000000000000000000080808080828341c3c00000000000000000003030303080d0e070f0000000000000000000101010101030381c40000000000000000004040405050a0e0e08100000000000000141414141818383c3c3c283c0000000000000006060606070c0f1010091000000000000000018181c1c1c203840402444000000000000000505050808080c0f0f09120000000000000000000142020203434481c480000000000000000000007090909091106130000000000000000000000c282828283c185000000000000000000006080a0a0b0b130714000000000000000000010182c2c2c30441c54000000000000000000090b0b0c0c0d13071500000000000001c2828283030344450502850000000000000070b0b0b0b0d0d0d12120a15000000000000000282c2c3030343438382458000000000000080a0a0c0c0c0c0e0f140a1600000000000001020202c343434343c40285c0000000004040404090c0d0d0d0e10140c17000141414141414283030303838404c543c5800060606060606060a0a0d0d0d0f0f110f1700000001818181818182c34343838404c345c00000607070707070b0b0c0e0f0f14140e160001c1c1c1c1c1c2828283c40405050503c50000606060606060606060b0e101010100f150000000001c1c1c1c1c1c1c303c444444305800000000000707070708080d101111120b16000000000000018181820202438404048285c0000000000040404070709090e0e11120b1700000000000001414202028283c44444c28580000000000000000000309090b0f0f1207170000000000000000000080c28282c38441c5c000000000000000002030505050a0d120816000000000000000101414142c2c4048482450000000000000000002030406090c1010081500000000000000008080c10142828303824540000000000000003040606060a0a0a0f0914000000000080c1418181818182c2c3c3c3048000306050507070707070b0b0b0e0e0e0f0f0000014141418181c1c1c1c1c1c2828283840000503040606060606060606060606060f100000810141814100c1014141c1c1c1c1c3c3e02050200000202010607070505040105110d000000000081018080400000004040c143028000000000000000000000001040404030506)
  | 4,3 => (6,92,132,0x12011c0000000000000000000000012131b031c00000000000000000000010121319041d00000000000000000001010111315051e0000000000000000c0f0f1214151b071e000000000000000080d0d12131519071f0000000000000000909111314151d071f0000000000a0a0a0f1313151b1d1e0a1e000000000000a0b0b131314171b1c091f000000000000b0b0c1112141517180920000000000000b0c0c0d131315161909210000000000000000d11131417191f0721000000000000000000d121217181b0622000000000000000000d0e0e16181b062300000000000000000000f1416191f05230000000000000000000000015181b032400000000000000000000000171a1d032400000000000000000001315192022052300000000000000000000011181c1e042400000000000000000000010171b1d042500000000000000000000f13191c1f05250000000000000000000001015171b042600000000000000000000e11131b2105260000000000000000c1112171c21220725000000000000000080d1013181d1e0726000000000000000000e1314181e220626000000000000000121414191e22220725000000000101315151a1a1e2323230a230000000000011141516161e1f1f1f09240000000000009090916171c1f20200925000000000000505050a17181e2020092600000000000000004090d11121f2207260000000000000000007090d1012220627000000000000000000305090c0e210628000000000000000000000090a0e15042800000000000000000000000050911032900000000000000000000000070e1503290000000000000000000030a11191f0528000000000000000000000070a151c0429000000000000000000000070a1119042a0000000000000000000030b0d151c052a0000000000000000000000a0d1218042b00000000000000000000a0c0e1417052b00000000000000006080c10141c22072a0000000000000000406080e10161e072b00000000000000000060d0f141b21062b000000000000000090e10181d1f25072a000000000070e1116191d1f2326260a28000000000060d101216171d1f24240a29000000000000911121213191d1e20092a000000000071011111317191a1e200a2a00000000000100910121317171a1c092b00000000000000c11131313171818082b00000000010111212131314141e230a2a000000000000b0012121214151a1f092b000000000000f1313131315161a1b092b00000000f0f121313141416171f230b2ab0b0b0f1212141415171b1d1f22240f28a0b0b0b10101313141517191b1e200f290000a0b0b0d1113131515171a1a1c0d2900000000b0b0f1314141616181e210b28000000a1012131515171a1d1d22220c26c0e111314141618181d1e1e2222220f23a0b0d111111141414191a1a1e1e1e0f24000000b0b0b0d10101516161a1a1a0c25000000000000b0b0c11141616161609250000000000000000a0d121517171707260000000000000000d0e11161717180726000000000000a0b0d0f14161618190925000000000000000000b0b0d131616062600000000000000000000a0b0d1316052600000000000000000000000000304022500000000000000000000002060e1404230000000000000000000000003090b03240000000000000000000000005070c0324000000000000000000000010305070423000000000000000000001010305070521000000000000000000003050a0c12051e0000000000000000000000006080d031f00000000000000000000002040a11041f000000000000000000000060d0f0f041e0000000000000000309090b0e0e13071c0000000000005070a090a0f0e0f0b0919000000000000103020506090a0904091a00000000000000000000204050703051c00000000000000000000000000101021e)
  | 4,4 => (41,136,94,0x333a024800000000000000a4c0d80d2400000000023252c323405490000008894a4b8c8e9001d20000002224252a2c343a0749000000009098a0c8e0f019240000026282e34383b430748949cb0c8d0e4ed050d102918026282e3233393d41420947008ca0b0b8bcd4ecf0f8252002026282b2c3337383c09490000009ca0bcd0d4e0f01d240000000282c30313538064a0000000098a0b0bcc4d0192c000000000002b2d2f30044b0000000000000000acb009300000000000000002d37024c000000000000b4ccf108112c000000000000000383e024c000000000000000000e405340000000000000003336024d000000000000000000c80538000000000000000323a024e000000000000c0d8f10811340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110052c0000000000000000040014c000000000000000000f005300000000000000384044034b00000000d0d8ed011110192403237373c3c40454545094600b8cccce0e0f1050504251c00909090e121217173d0948001414142838384c4ce42524000000006060a0f14350649000000000000001828d80d280000000000000000036014b00000000000000000028052c0000000000000000006014c000000000000000000540530000000000000011111b034b0000000000000000007005300000000000000000019014d0000000000000000385409340000000000000000011014e000000000000000034340938000000000000909090e044d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e014b0000000000000000006805300000000000000000016014c000000000000004854640d2c00000000e1215161b2206490038484c5c787c8890a8251800c0e0f151b1c1e2227094700202434445c607088902520607090f1116181e23260a480000001c3c48587088901d2400000000e121822242606490000004058788094b0b41d20000000a10181c212528074900000000586078949c90192400000141a211e1f21250748405c484c68748090c0d82918000000016191d1e262d064700000048586468809cb81d1c00f1316181c222327290946000000404850647c808c1d2000000000d0e11161b1d064a0000000000282c344c581530000000000000000000b014e)
  | 5,1 => (1,60,162,0x501050000000000000000000000000000000001414081800000000000000000000000000000606060604060000000000000000000000000001c1c1c1c1c141c000000000000000000000000080808080808060800000000000000000000000202020202020241c24000000000000000000000909090909090909080a0000000000000000028282828282828282828282800000000000000000a0a0a0a0a0a0a0a0b0b0a0b0000000000000000000002c2c2c2c2c2c2c30203000000000000000000000000b0b0b0b0b0c0c070d0000000000000000000002828282828303434203400000000000000000000000b0b0b0b0b0d0e070e000000000000000000000002c2c30303030381c3c000000000000000000000b0b0c0c0d0d0d0f080f000000000000000000000002c3434343838381c40000000000000000000000d0d0d0e0e0f0f0f081000000000000000000303030383c3c3c3c3c3c283c00000000000000000c0c0d0d0f10101010100a1000000000000000000000000343840444444441c440000000000000000000000080f0f111111110712000000000000000000000000040404848484818480000000000000000000000000211111212130613000000000000000000000000000444444444c145000000000000000000000000007121212121406140000000000000000000000000384448484c4c1854000000000000000000000e0f0f1111131414081500000000000000000343c3c3c3c4850505050285000000000000000000b0e10101010131515150a150000000000000000020303c4040444450545428580000000000000000090d0f0f1112121414160a160000000000000000010283434404848484854285c0000000000000004050a0a0e1113131313160b1700000000000141414142c3c484c4c505058583458000000000000060606060c101212141414140c170000000000018001c1c1c3440404c54545454345c0000000000000000080d0d111415151515150a16000000000000020003848505050505050505030500000000000000000090f12121515151515150a150000000000000000000283c3c4c54545454542458000000000000000000040a1013131414141609160000000000000000000102c2c404048484854245c0000000000000000050b0b090b0f0f0f13160a170000000000000000014202828282840505858285800000000000000000206060b0b0b0b1114140a170000000000000000004183030303030444454285c00000000000000000c0c0c0c0c0a0c1015150a16000000000000000003420202c30444850505028500000000000000000000407090b0c0d1111110915000000000000000000c141c24283030303048285400000000000000040708080c0d0d0d0d12120b14000000000102020303030343434343444444438480507070a0a0a0c0c0c0c0c0c0c0c0f0f0f0f120f000001428282828282828282828282828282840400202060808090b0a0a0a0b0b0b0b0b0b0b0b12100141c181c281c1c1c24282c2c2c2c2c2c2c2c483f0607020205040509090a0a0a0a0a0a050708130d00000000018202020200000000c0c0c0c142038280000050000000000000000010505050505011006)
  | 5,2 => (5,91,108,0x1c011c00000000000000000001a1b021d0000000000000000016191c031e00000000000001616171c1d051e00000000000121515181b1d061f00000000a0f131318191d1d081f0000a0a1010171a1d1e1e1e0a1e0000b0b0b0b151a1b1e1f1f0a1f0000000000c12191b1d1f1f07200000000000d0d171b1b1e1e072100000000000141b1c1c1c2106210000000000000191c1d1d2005220000000000000161b1d1d1e05230000000000000191c1c1f2205230000000000000161a1a1f200524000000000001117171e2022062400000000000001c2020232305230000000000000191e2021210524000000000000000001f212203250000000000000000020222303250000000000000000020212303260000000000000001f1f2123042600000000000001c20222224052500000000000001721212123052600000000000181e212222220626000000018192122222323230825000191e20222323232323230a230000c0c101f2224242424240a240000000000d1423232424240725000000000081d21212323230726000000000001e1e2121212606260000000000000191e1e1e25052700000000000001919191923052800000000000001a1a1a2027052800000000000001b1b1b1b250529000000000001b1b1b1c2227062900000000000001c1d252727052800000000000001d1d222226052900000000000000000101622032a00000000000000000141e24032a00000000000000000121d21032b000000000000000111b1c26042b0000000000000191c212627052a000000000000013171e2326052b000000000001318191e2127062b00000001417191d20242828082a00014151a1f1f25252828280a280001111151d1f20202525250a290000000151b1b1e20202020082a0000000161c1c1f21212127082a00000001c1c1d1d20212122082b000191b1b1d1d1e202022270a2b000191c1c1e1e1e212226280a2a000161a1a1c1d1f1f2121230a2b000151a1a1b1e1e1f1f22260a2b00016191b1c1e1e1e2124270a2a000161c1c1c1f1f222527270a2800011171b1d1d1d202022220a2900000001b1d1d1e1e202023082900016161c1c1e1e1e1e24240a28000171a1c1f1f1f1f2424240a260001d1f1f1f1f1f232323230a23000181c1e1e1e1e1e1e1e1e0a240000000001c1f1f1f1f1f1f07250000000191d1f1f1f1f1f200825000000000001d1d1e1e1e200626000000000001a1c1c1c1f2006260000000000a0a191d1f1f2107250000000000505090b0b1d20072600000000202060c0c0c101008260000000010707070d0d151a08250000404040b0c1115151a1c0a2300000000006070c0d101517072400000000304070d0e0e0e0e0824000000002080909090c0d0d0823000030303030708080c0d110a2100002020307080d131316180a1e0000000000203080f0f1119071f00000000000030b0b0b1414061f00000000007070a11111117071e0000307070c0c0c121216170a1c8080c0c0c0c0d11121010100c1a00303070909090a0d0c0d0b0b1c0000000040a0a0708090a07081e000000000000505020304050620000000000000000000002020225)
  | 5,3 => (44,138,94,0x108051c000000000000000003d01480000000000000000f10809200000000000000003b3f024900000000000000e4e9100d24000000000373a3f4445054800000000000000f105080d2400000000036373c3d4505490000c8d4dcecf5051514212323238383d42424646460a46bcbccccce4f4f50d0d0c291c0000030373a3d3e3e3e0748000000acd4e8ecf8fcfc1d240000000393b3d3f3f4606490000000000ececf8f90415280000000003a3c3c3c41054b0000000000e8ecf50118152c00000000038393c3e41054c00000000ccdce4f5011019300000000003b3e3f4449054b0000000000d4f4f4fd1015300000000000000000043014d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114052c0000000000040464646044900000001050519191918191800000000041414141410547000000000109090909081520000000000004142424204490000000000fd0505051015240000000002727273f44054a0000000000009090a0a4112c0000000002424282828054b00000000009494a4a4a415300000000202024262626064c00000000009c9c9c9c9c152c0000000002222222227054c000000000000000000880534000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022014b00000000000074889cc011240000000222c3737373d064600000000009cd8d8d8e0151c000000000203333333805480000000000bcbcbce4e415200000000002b2b2b34340549000000009c9c9cc4c4c419240000027272b2b2c343c0748000000a0a0b0b0b0c0e41d2400023232729292d33330849808090a8a8a8b8b8dcf42922525252b2b3338353d3e0a46888888a4a8bcc0cce0e8291c000000024252a2b2e3106490000000000848894acb0152c0000000000000000026014d)
  | 6,1 => (5,94,100,0x1a011a000000000000000001a1b021b0000000000000001b1b1b031c000000000001a1b1b1c1c051c0000000001a1a1a1a1c1d061d0000000001b1b1b1b1b1d061e000001b1c1c1c1c1c1c1e081e0000000001c1c1c1d1d1d061f000001b1d1d1d1d1e1e1e081f01c1c1d1d1e1e1e1e1e1e0a1e01c1c1c1c1e1f1f1f1f1f0a1f01b1d1d1d1d1f202020200a20000001d1d1e1e2020202008210000000001f1f212121210621000000000002020212122052200000000000202020202205230000000000000212121230423000000000000000212222032400000000000002022232304240000000000021232323230523000000000001f222424240524000000000002020232424052500000000021212123232506250000000000021212121240526000000000222222222225062600000232323232323252508250000000002323232323230626000000000242424242424062600000242424242424242408250232323232323232323230a230242424242424242424240a240252525252525252525250a2500000252525252525252508260000000001c26262626260626000000000001c1c2626270527000000000001b1b1d1e27052800000000000001c1d262804280000000000000001d2024032900000000000001c20252704290000000000021252528280528000000000001e252526260529000000000001e23242627052a0000000001f2025252728062a000000000001f23252628052b000000000202024242729062b000002020212327282a2a082a000000000212227282828062b000000000222529292929062b000002125282929292929082a0222628282828282828280a280232326262929292929290a290232323232729292929290a2a02324242427272828282a0a2a0230024242424262626290a2b00023232323232323272a092b024242424242424282a2a0a2a0220000242424252528280a2b000000000232525252529062b000002124262626262929082a0222526262626262828280a2800000000025252525252506290000000000000262626260429000000000000026262626042800000002525252525252507260232323232323232323230a230242424242424242424240a240121212202324242424240a250001313132323232323250925000000000132121212124062600000000012141e1e222506260000011131616191b1e220825000000000141417191a1c062600000000015151617171b0626000001313151516181a1a082501313141414141a1b1d1d0a2300000000011111219191906240000000000000101013130424000000000000011111313042300000000e111112121315072100e0e0f1010131517191c0a1e00c0c0d0d0f11111416160a1fd0d0d0d0d0e111414141a0b1fe0e0e0e0f151515151b1b0b1ee0e0f13131315151618190b1c00d0f14141313141414140a1d000000c0e1111111011120820000000000000f0f0f0f0f0522000000000000000100d0d0324000000000000000000e0d0226)
  | 6,2 => (47,140,95,0x4345024700000000007e86868c8c0a8c0000000000f10d0d1110151c0000000000020a122228224000000003d3e4343454606480000000000008286888c089200000000f8f90909111819240001f1f1f9fa1a2a2a38424000000003f40444444460649000000008082888a8a8a0c920000fd051115151919182121fa0a1a2a3232323232305233e4040424547474747470a477e7e7e82868c8c8e8e8e149000010101011111191918212400000000020a222222482a480000000000000414148034a0000000000000000008c029600000000000000010d28092c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094940496000000000000000121200930000000000000023232301a600000000000047474747044b0000008e8e8e8e8e8e8e0e9319191919191919191918291a223a3a3a3a3a3a3a3a38523b53535353535353c47470a4800006c6c6c6c6c7a7a7a10920000000000d4d4ececec152400000000000001e1e1e01a500000000000000000033014b00000000000000006262049600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003838024b00000000000000007272049800000000000000dcdce80d30000000000001a9b9b9d82258000003636363838393b074968686c6c7074747a8288148cd0d0d4d4dce0e4f0f8f8291da9a9a9a9a9b1c1e1e1e05240036363636373d3d3d3e0948000000006c6c6e76767a0c9200000000d4dcf0f0f11019240001a1b1c9c9e1f20a284240000000037373a3c3d3f06490000000070707274747c0c920000d8d8e0e0e4ecf4f4212001b1b1b8000001e9f2004a38000000000000000003c0149)
  | 7,1 => (47,140,87,0x46014700000000000000008c028c00000000000000011c051c000000000000023a38124000000000044464648044800000000008888888e089200000001151515152015240002323232323242403a4000000464646464646064900008e8e8e8e8e8e8e0e9200011d1d1d1d1d1d1c1d223232323232323232304a34747474747474747470947009090909090909090109001212121212121212021264a4a4a4a4a4a4a4a484a480000000494949494a054a000000000000009094049600000000000000012c052c00000000000000000000000000000000000004b014c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096029600000000000000000000000000000000000002480a6000000000000004949024b0000000090909090900a931919191919191919182519fa3a3a3a3a3a3a3a384a38048484848484848480848007a7a7a84848c8c8c1092f8f8f9050505050504252400000001e1e1e1f9f82a5000000000000003b3b024b000000000000000076029600000000000000000000000000000000000001c80a6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039014b00000000000000000000000000000000000000f0053000000000000001e9e8125800000003d3d3d3f4305497c7c7c7c86868a8a8c128cfcfcfcfd1111191918251c01e1e1f22a2a3a3a384243d3d3d42424646464609487c7c7c82828282828a12920000f4f4f5010105201d240001e9e9ea021a1a403a40000003e3e3e4141440649000078787c7e7e82880e920000f0fcfcfd0d15141d200001f20202022222303a400000000003c3c003f044c)
  | _,_ => (0,0,0,0)

def F (r k : ℕ) : ℕ → ℕ → ℕ := fun m b => bell (r+k) m b (certified stages r k)

def RO (r k : ℕ) : ℕ → Bool := rowOK (stages r (k+1)) (F r k)

theorem verified_1 : verifiedLayers stages 1 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_0_0 : Holds (everyFrom (RO 2 0) 0 8 = true) := ⟨by decide +kernel⟩

theorem v_2_0 : verifyStage (stages 2 (0+1)) (F 2 0) = true :=
  verifyStage_of_rows (stages 2 (0+1)) (F 2 0) 8 rfl
    (every_append 8 (every_zero (RO 2 0)) v_2_0_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_1_0 : Holds (everyFrom (RO 2 1) 0 16 = true) := ⟨by decide +kernel⟩

theorem v_2_1 : verifyStage (stages 2 (1+1)) (F 2 1) = true :=
  verifyStage_of_rows (stages 2 (1+1)) (F 2 1) 16 rfl
    (every_append 16 (every_zero (RO 2 1)) v_2_1_0.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_0 : Holds (everyFrom (RO 2 2) 0 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_2_1 : Holds (everyFrom (RO 2 2) 15 17 = true) := ⟨by decide +kernel⟩

theorem v_2_2 : verifyStage (stages 2 (2+1)) (F 2 2) = true :=
  verifyStage_of_rows (stages 2 (2+1)) (F 2 2) 32 rfl
    (every_append 32 (every_append 15 (every_zero (RO 2 2)) v_2_2_0.out rfl) v_2_2_1.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_0 : Holds (everyFrom (RO 2 3) 0 23 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_1 : Holds (everyFrom (RO 2 3) 23 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_2 : Holds (everyFrom (RO 2 3) 35 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_3_3 : Holds (everyFrom (RO 2 3) 53 6 = true) := ⟨by decide +kernel⟩

theorem v_2_3 : verifyStage (stages 2 (3+1)) (F 2 3) = true :=
  verifyStage_of_rows (stages 2 (3+1)) (F 2 3) 59 rfl
    (every_append 59 (every_append 53 (every_append 35 (every_append 23 (every_zero (RO 2 3)) v_2_3_0.out rfl) v_2_3_1.out rfl) v_2_3_2.out rfl) v_2_3_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_0 : Holds (everyFrom (RO 2 4) 0 32 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_1 : Holds (everyFrom (RO 2 4) 32 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_2 : Holds (everyFrom (RO 2 4) 49 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_4_3 : Holds (everyFrom (RO 2 4) 78 13 = true) := ⟨by decide +kernel⟩

theorem v_2_4 : verifyStage (stages 2 (4+1)) (F 2 4) = true :=
  verifyStage_of_rows (stages 2 (4+1)) (F 2 4) 91 rfl
    (every_append 91 (every_append 78 (every_append 49 (every_append 32 (every_zero (RO 2 4)) v_2_4_0.out rfl) v_2_4_1.out rfl) v_2_4_2.out rfl) v_2_4_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_0 : Holds (everyFrom (RO 2 5) 0 121 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_2_5_1 : Holds (everyFrom (RO 2 5) 121 13 = true) := ⟨by decide +kernel⟩

theorem v_2_5 : verifyStage (stages 2 (5+1)) (F 2 5) = true :=
  verifyStage_of_rows (stages 2 (5+1)) (F 2 5) 134 rfl
    (every_append 134 (every_append 121 (every_zero (RO 2 5)) v_2_5_0.out rfl) v_2_5_1.out rfl)

theorem verified_2 : verifiedLayers stages 2 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_2_0
  · exact v_2_1
  · exact v_2_2
  · exact v_2_3
  · exact v_2_4
  · exact v_2_5
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_0 : Holds (everyFrom (RO 3 0) 0 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_1 : Holds (everyFrom (RO 3 0) 6 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_0_2 : Holds (everyFrom (RO 3 0) 15 1 = true) := ⟨by decide +kernel⟩

theorem v_3_0 : verifyStage (stages 3 (0+1)) (F 3 0) = true :=
  verifyStage_of_rows (stages 3 (0+1)) (F 3 0) 16 rfl
    (every_append 16 (every_append 15 (every_append 6 (every_zero (RO 3 0)) v_3_0_0.out rfl) v_3_0_1.out rfl) v_3_0_2.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_0 : Holds (everyFrom (RO 3 1) 0 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_1 : Holds (everyFrom (RO 3 1) 6 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_2 : Holds (everyFrom (RO 3 1) 12 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_3 : Holds (everyFrom (RO 3 1) 17 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_1_4 : Holds (everyFrom (RO 3 1) 21 11 = true) := ⟨by decide +kernel⟩

theorem v_3_1 : verifyStage (stages 3 (1+1)) (F 3 1) = true :=
  verifyStage_of_rows (stages 3 (1+1)) (F 3 1) 32 rfl
    (every_append 32 (every_append 21 (every_append 17 (every_append 12 (every_append 6 (every_zero (RO 3 1)) v_3_1_0.out rfl) v_3_1_1.out rfl) v_3_1_2.out rfl) v_3_1_3.out rfl) v_3_1_4.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_0 : Holds (everyFrom (RO 3 2) 0 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_1 : Holds (everyFrom (RO 3 2) 13 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_2 : Holds (everyFrom (RO 3 2) 21 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_3 : Holds (everyFrom (RO 3 2) 25 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_4 : Holds (everyFrom (RO 3 2) 28 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_5 : Holds (everyFrom (RO 3 2) 31 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_6 : Holds (everyFrom (RO 3 2) 34 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_7 : Holds (everyFrom (RO 3 2) 38 14 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_2_8 : Holds (everyFrom (RO 3 2) 52 12 = true) := ⟨by decide +kernel⟩

theorem v_3_2 : verifyStage (stages 3 (2+1)) (F 3 2) = true :=
  verifyStage_of_rows (stages 3 (2+1)) (F 3 2) 64 rfl
    (every_append 64 (every_append 52 (every_append 38 (every_append 34 (every_append 31 (every_append 28 (every_append 25 (every_append 21 (every_append 13 (every_zero (RO 3 2)) v_3_2_0.out rfl) v_3_2_1.out rfl) v_3_2_2.out rfl) v_3_2_3.out rfl) v_3_2_4.out rfl) v_3_2_5.out rfl) v_3_2_6.out rfl) v_3_2_7.out rfl) v_3_2_8.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_0 : Holds (everyFrom (RO 3 3) 0 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_1 : Holds (everyFrom (RO 3 3) 29 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_2 : Holds (everyFrom (RO 3 3) 33 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_3 : Holds (everyFrom (RO 3 3) 40 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_4 : Holds (everyFrom (RO 3 3) 44 2 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_5 : Holds (everyFrom (RO 3 3) 46 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_6 : Holds (everyFrom (RO 3 3) 50 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_7 : Holds (everyFrom (RO 3 3) 57 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_8 : Holds (everyFrom (RO 3 3) 78 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_9 : Holds (everyFrom (RO 3 3) 87 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_3_10 : Holds (everyFrom (RO 3 3) 96 5 = true) := ⟨by decide +kernel⟩

theorem v_3_3 : verifyStage (stages 3 (3+1)) (F 3 3) = true :=
  verifyStage_of_rows (stages 3 (3+1)) (F 3 3) 101 rfl
    (every_append 101 (every_append 96 (every_append 87 (every_append 78 (every_append 57 (every_append 50 (every_append 46 (every_append 44 (every_append 40 (every_append 33 (every_append 29 (every_zero (RO 3 3)) v_3_3_0.out rfl) v_3_3_1.out rfl) v_3_3_2.out rfl) v_3_3_3.out rfl) v_3_3_4.out rfl) v_3_3_5.out rfl) v_3_3_6.out rfl) v_3_3_7.out rfl) v_3_3_8.out rfl) v_3_3_9.out rfl) v_3_3_10.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_0 : Holds (everyFrom (RO 3 4) 0 59 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_1 : Holds (everyFrom (RO 3 4) 59 4 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_2 : Holds (everyFrom (RO 3 4) 63 21 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_3 : Holds (everyFrom (RO 3 4) 84 55 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_4 : Holds (everyFrom (RO 3 4) 139 8 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_3_4_5 : Holds (everyFrom (RO 3 4) 147 9 = true) := ⟨by decide +kernel⟩

theorem v_3_4 : verifyStage (stages 3 (4+1)) (F 3 4) = true :=
  verifyStage_of_rows (stages 3 (4+1)) (F 3 4) 156 rfl
    (every_append 156 (every_append 147 (every_append 139 (every_append 84 (every_append 63 (every_append 59 (every_zero (RO 3 4)) v_3_4_0.out rfl) v_3_4_1.out rfl) v_3_4_2.out rfl) v_3_4_3.out rfl) v_3_4_4.out rfl) v_3_4_5.out rfl)

theorem verified_3 : verifiedLayers stages 3 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_3_0
  · exact v_3_1
  · exact v_3_2
  · exact v_3_3
  · exact v_3_4
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_0 : Holds (everyFrom (RO 4 0) 0 10 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_1 : Holds (everyFrom (RO 4 0) 10 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_2 : Holds (everyFrom (RO 4 0) 17 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_0_3 : Holds (everyFrom (RO 4 0) 22 10 = true) := ⟨by decide +kernel⟩

theorem v_4_0 : verifyStage (stages 4 (0+1)) (F 4 0) = true :=
  verifyStage_of_rows (stages 4 (0+1)) (F 4 0) 32 rfl
    (every_append 32 (every_append 22 (every_append 17 (every_append 10 (every_zero (RO 4 0)) v_4_0_0.out rfl) v_4_0_1.out rfl) v_4_0_2.out rfl) v_4_0_3.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_0 : Holds (everyFrom (RO 4 1) 0 16 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_1 : Holds (everyFrom (RO 4 1) 16 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_2 : Holds (everyFrom (RO 4 1) 23 3 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_3 : Holds (everyFrom (RO 4 1) 26 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_4 : Holds (everyFrom (RO 4 1) 31 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_1_5 : Holds (everyFrom (RO 4 1) 43 17 = true) := ⟨by decide +kernel⟩

theorem v_4_1 : verifyStage (stages 4 (1+1)) (F 4 1) = true :=
  verifyStage_of_rows (stages 4 (1+1)) (F 4 1) 60 rfl
    (every_append 60 (every_append 43 (every_append 31 (every_append 26 (every_append 23 (every_append 16 (every_zero (RO 4 1)) v_4_1_0.out rfl) v_4_1_1.out rfl) v_4_1_2.out rfl) v_4_1_3.out rfl) v_4_1_4.out rfl) v_4_1_5.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_0 : Holds (everyFrom (RO 4 2) 0 29 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_1 : Holds (everyFrom (RO 4 2) 29 5 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_2 : Holds (everyFrom (RO 4 2) 34 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_3 : Holds (everyFrom (RO 4 2) 40 12 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_4 : Holds (everyFrom (RO 4 2) 52 26 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_5 : Holds (everyFrom (RO 4 2) 78 9 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_2_6 : Holds (everyFrom (RO 4 2) 87 5 = true) := ⟨by decide +kernel⟩

theorem v_4_2 : verifyStage (stages 4 (2+1)) (F 4 2) = true :=
  verifyStage_of_rows (stages 4 (2+1)) (F 4 2) 92 rfl
    (every_append 92 (every_append 87 (every_append 78 (every_append 52 (every_append 40 (every_append 34 (every_append 29 (every_zero (RO 4 2)) v_4_2_0.out rfl) v_4_2_1.out rfl) v_4_2_2.out rfl) v_4_2_3.out rfl) v_4_2_4.out rfl) v_4_2_5.out rfl) v_4_2_6.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_0 : Holds (everyFrom (RO 4 3) 0 49 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_1 : Holds (everyFrom (RO 4 3) 49 43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_2 : Holds (everyFrom (RO 4 3) 92 38 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_4_3_3 : Holds (everyFrom (RO 4 3) 130 6 = true) := ⟨by decide +kernel⟩

theorem v_4_3 : verifyStage (stages 4 (3+1)) (F 4 3) = true :=
  verifyStage_of_rows (stages 4 (3+1)) (F 4 3) 136 rfl
    (every_append 136 (every_append 130 (every_append 92 (every_append 49 (every_zero (RO 4 3)) v_4_3_0.out rfl) v_4_3_1.out rfl) v_4_3_2.out rfl) v_4_3_3.out rfl)

theorem verified_4 : verifiedLayers stages 4 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_4_0
  · exact v_4_1
  · exact v_4_2
  · exact v_4_3
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_0 : Holds (everyFrom (RO 5 0) 0 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_1 : Holds (everyFrom (RO 5 0) 11 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_2 : Holds (everyFrom (RO 5 0) 22 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_3 : Holds (everyFrom (RO 5 0) 28 11 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_4 : Holds (everyFrom (RO 5 0) 39 13 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_0_5 : Holds (everyFrom (RO 5 0) 52 8 = true) := ⟨by decide +kernel⟩

theorem v_5_0 : verifyStage (stages 5 (0+1)) (F 5 0) = true :=
  verifyStage_of_rows (stages 5 (0+1)) (F 5 0) 60 rfl
    (every_append 60 (every_append 52 (every_append 39 (every_append 28 (every_append 22 (every_append 11 (every_zero (RO 5 0)) v_5_0_0.out rfl) v_5_0_1.out rfl) v_5_0_2.out rfl) v_5_0_3.out rfl) v_5_0_4.out rfl) v_5_0_5.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_0 : Holds (everyFrom (RO 5 1) 0 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_1 : Holds (everyFrom (RO 5 1) 20 15 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_2 : Holds (everyFrom (RO 5 1) 35 6 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_3 : Holds (everyFrom (RO 5 1) 41 22 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_4 : Holds (everyFrom (RO 5 1) 63 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_1_5 : Holds (everyFrom (RO 5 1) 83 8 = true) := ⟨by decide +kernel⟩

theorem v_5_1 : verifyStage (stages 5 (1+1)) (F 5 1) = true :=
  verifyStage_of_rows (stages 5 (1+1)) (F 5 1) 91 rfl
    (every_append 91 (every_append 83 (every_append 63 (every_append 41 (every_append 35 (every_append 20 (every_zero (RO 5 1)) v_5_1_0.out rfl) v_5_1_1.out rfl) v_5_1_2.out rfl) v_5_1_3.out rfl) v_5_1_4.out rfl) v_5_1_5.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_0 : Holds (everyFrom (RO 5 2) 0 52 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_1 : Holds (everyFrom (RO 5 2) 52 74 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_5_2_2 : Holds (everyFrom (RO 5 2) 126 12 = true) := ⟨by decide +kernel⟩

theorem v_5_2 : verifyStage (stages 5 (2+1)) (F 5 2) = true :=
  verifyStage_of_rows (stages 5 (2+1)) (F 5 2) 138 rfl
    (every_append 138 (every_append 126 (every_append 52 (every_zero (RO 5 2)) v_5_2_0.out rfl) v_5_2_1.out rfl) v_5_2_2.out rfl)

theorem verified_5 : verifiedLayers stages 5 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_5_0
  · exact v_5_1
  · exact v_5_2
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_0 : Holds (everyFrom (RO 6 0) 0 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_1 : Holds (everyFrom (RO 6 0) 20 18 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_2 : Holds (everyFrom (RO 6 0) 38 7 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_3 : Holds (everyFrom (RO 6 0) 45 20 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_4 : Holds (everyFrom (RO 6 0) 65 17 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_0_5 : Holds (everyFrom (RO 6 0) 82 12 = true) := ⟨by decide +kernel⟩

theorem v_6_0 : verifyStage (stages 6 (0+1)) (F 6 0) = true :=
  verifyStage_of_rows (stages 6 (0+1)) (F 6 0) 94 rfl
    (every_append 94 (every_append 82 (every_append 65 (every_append 45 (every_append 38 (every_append 20 (every_zero (RO 6 0)) v_6_0_0.out rfl) v_6_0_1.out rfl) v_6_0_2.out rfl) v_6_0_3.out rfl) v_6_0_4.out rfl) v_6_0_5.out rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_0 : Holds (everyFrom (RO 6 1) 0 90 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_1 : Holds (everyFrom (RO 6 1) 90 41 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_6_1_2 : Holds (everyFrom (RO 6 1) 131 9 = true) := ⟨by decide +kernel⟩

theorem v_6_1 : verifyStage (stages 6 (1+1)) (F 6 1) = true :=
  verifyStage_of_rows (stages 6 (1+1)) (F 6 1) 140 rfl
    (every_append 140 (every_append 131 (every_append 90 (every_zero (RO 6 1)) v_6_1_0.out rfl) v_6_1_1.out rfl) v_6_1_2.out rfl)

theorem verified_6 : verifiedLayers stages 6 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_6_0
  · exact v_6_1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_0 : Holds (everyFrom (RO 7 0) 0 88 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_1 : Holds (everyFrom (RO 7 0) 88 43 = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def v_7_0_2 : Holds (everyFrom (RO 7 0) 131 9 = true) := ⟨by decide +kernel⟩

theorem v_7_0 : verifyStage (stages 7 (0+1)) (F 7 0) = true :=
  verifyStage_of_rows (stages 7 (0+1)) (F 7 0) 140 rfl
    (every_append 140 (every_append 131 (every_append 88 (every_zero (RO 7 0)) v_7_0_0.out rfl) v_7_0_1.out rfl) v_7_0_2.out rfl)

theorem verified_7 : verifiedLayers stages 7 = true := by
  apply verifiedLayers_intro
  intro k hk
  interval_cases k
  · exact v_7_0
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem verified (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : verifiedLayers stages r = true := by
  interval_cases r
  · exact verified_1
  · exact verified_2
  · exact verified_3
  · exact verified_4
  · exact verified_5
  · exact verified_6
  · exact verified_7

end St0

namespace B143

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 180 | 3 => 189 | 4 => 180 | 5 => 179 | 6 => 191 | 7 => 191 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 55 | 3 => 85 | 4 => 112 | 5 => 127 | 6 => 138 | 7 => 142 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 143) (cut r) 143 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 55)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 55 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 55) (Nat.pow 2 85)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 55 from rfl, show cb 3 = 85 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 55) (Nat.pow 2 85) (Nat.pow 2 112)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 55 from rfl, show cb 3 = 85 from rfl, show cb 4 = 112 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 55) (Nat.pow 2 85) (Nat.pow 2 112) (Nat.pow 2 127)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 55 from rfl, show cb 3 = 85 from rfl, show cb 4 = 112 from rfl, show cb 5 = 127 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 55) (Nat.pow 2 85) (Nat.pow 2 112) (Nat.pow 2 127) (Nat.pow 2 138)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 55 from rfl, show cb 3 = 85 from rfl, show cb 4 = 112 from rfl, show cb 5 = 127 from rfl, show cb 6 = 138 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_143_c0 : Holds (levelK K6 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 143 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 142 ≤ a := h1
  exact R6 c rej_143_c0.out (by omega) (by omega) hf hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 143 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 143) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 143)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_143 c)
    A hA h160 hbA hmaxb hcard

end B143

namespace B144

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 180 | 3 => 191 | 4 => 178 | 5 => 185 | 6 => 190 | 7 => 184 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 49 | 3 => 74 | 4 => 103 | 5 => 122 | 6 => 132 | 7 => 141 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 144) (cut r) 144 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 49)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 49 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 49) (Nat.pow 2 74)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 49 from rfl, show cb 3 = 74 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 49) (Nat.pow 2 74) (Nat.pow 2 103)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 49 from rfl, show cb 3 = 74 from rfl, show cb 4 = 103 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 49) (Nat.pow 2 74) (Nat.pow 2 103) (Nat.pow 2 122)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 49 from rfl, show cb 3 = 74 from rfl, show cb 4 = 103 from rfl, show cb 5 = 122 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 49) (Nat.pow 2 74) (Nat.pow 2 103) (Nat.pow 2 122) (Nat.pow 2 132)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 49 from rfl, show cb 3 = 74 from rfl, show cb 4 = 103 from rfl, show cb 5 = 122 from rfl, show cb 6 = 132 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_141_c0 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_141_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_144_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c rej_144_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_144_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_142_c0 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_142_c1 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_144_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R5 c rej_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_144_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_143_c0 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_144_143_c1 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_144_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R5 c rej_144_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_144_143_c1.out (by omega) (by omega) hf hst

theorem rej_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 144 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 141 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    obtain rfl : a = 141 := by omega
    exact rej_144_141 c hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      obtain rfl : a = 142 := by omega
      exact rej_144_142 c hst
    ·
      obtain rfl : a = 143 := by omega
      exact rej_144_143 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 144 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 144) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 144)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_144 c)
    A hA h160 hbA hmaxb hcard

end B144

namespace B145

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 180 | 3 => 196 | 4 => 178 | 5 => 181 | 6 => 183 | 7 => 183 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 42 | 3 => 67 | 4 => 96 | 5 => 119 | 6 => 131 | 7 => 140 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 145) (cut r) 145 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 42)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 42 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 42) (Nat.pow 2 67)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 42 from rfl, show cb 3 = 67 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 42) (Nat.pow 2 67) (Nat.pow 2 96)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 42 from rfl, show cb 3 = 67 from rfl, show cb 4 = 96 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 42) (Nat.pow 2 67) (Nat.pow 2 96) (Nat.pow 2 119)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 42 from rfl, show cb 3 = 67 from rfl, show cb 4 = 96 from rfl, show cb 5 = 119 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 42) (Nat.pow 2 67) (Nat.pow 2 96) (Nat.pow 2 119) (Nat.pow 2 131)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 42 from rfl, show cb 3 = 67 from rfl, show cb 4 = 96 from rfl, show cb 5 = 119 from rfl, show cb 6 = 131 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_140_c0 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_140_c1 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_145_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R5 c rej_145_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_145_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_141_c0 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_141_c1 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_145_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R5 c rej_145_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_145_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_142_c0 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_142_c1 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_142_c2 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_145_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R5 c rej_145_142_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c rej_145_142_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_145_142_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_143_c0 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_143_c1 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_143_c2 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_145_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R5 c rej_145_143_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c rej_145_143_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_145_143_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_144_c0 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_144_c1 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_145_144_c2 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_145_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 131 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R5 c rej_145_144_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c rej_145_144_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_145_144_c2.out (by omega) (by omega) hf hst

theorem rej_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 145 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 140 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      obtain rfl : a = 140 := by omega
      exact rej_145_140 c hst
    ·
      obtain rfl : a = 141 := by omega
      exact rej_145_141 c hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      obtain rfl : a = 142 := by omega
      exact rej_145_142 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact rej_145_143 c hst
      ·
        obtain rfl : a = 144 := by omega
        exact rej_145_144 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 145 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 145) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 145)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_145 c)
    A hA h160 hbA hmaxb hcard

end B145

namespace B146

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 180 | 3 => 195 | 4 => 177 | 5 => 183 | 6 => 181 | 7 => 184 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 37 | 3 => 63 | 4 => 90 | 5 => 116 | 6 => 130 | 7 => 139 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 146) (cut r) 146 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 37)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 37 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 37) (Nat.pow 2 63)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 37 from rfl, show cb 3 = 63 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 37) (Nat.pow 2 63) (Nat.pow 2 90)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 37 from rfl, show cb 3 = 63 from rfl, show cb 4 = 90 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 37) (Nat.pow 2 63) (Nat.pow 2 90) (Nat.pow 2 116)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 37 from rfl, show cb 3 = 63 from rfl, show cb 4 = 90 from rfl, show cb 5 = 116 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 37) (Nat.pow 2 63) (Nat.pow 2 90) (Nat.pow 2 116) (Nat.pow 2 130)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 37 from rfl, show cb 3 = 63 from rfl, show cb 4 = 90 from rfl, show cb 5 = 116 from rfl, show cb 6 = 130 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_139_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_139_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_139_c2 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R5 c rej_146_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c rej_146_139_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_139_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_140_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_140_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_140_c2 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R5 c rej_146_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c rej_146_140_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_140_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_141_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_141_c1 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_141_c2 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R5 c rej_146_141_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c rej_146_141_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_141_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_142_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_142_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_142_c2 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_142_c3 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_146_142_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_142_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      exact R5 c rej_146_142_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_142_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_143_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_143_c1 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_143_c2 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_143_c3 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_146_143_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_143_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c rej_146_143_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_143_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_144_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_144_c1 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_144_c2 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_144_c3 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_144_c4 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_144_c5 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      exact R5 c rej_146_144_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_146_144_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_146_144_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      exact R5 c rej_146_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c rej_146_144_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_146_144_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_145_c0 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_145_c1 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_145_c2 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_145_c3 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_146_145_c4 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_146_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 130 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_146_145_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_146_145_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      exact R5 c rej_146_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c rej_146_145_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_146_145_c4.out (by omega) (by omega) hf hst

theorem rej_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 146 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 139 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      obtain rfl : a = 139 := by omega
      exact rej_146_139 c hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact rej_146_140 c hst
      ·
        obtain rfl : a = 141 := by omega
        exact rej_146_141 c hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        obtain rfl : a = 142 := by omega
        exact rej_146_142 c hst
      ·
        obtain rfl : a = 143 := by omega
        exact rej_146_143 c hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        obtain rfl : a = 144 := by omega
        exact rej_146_144 c hst
      ·
        obtain rfl : a = 145 := by omega
        exact rej_146_145 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 146 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 146) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 146)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_146 c)
    A hA h160 hbA hmaxb hcard

end B146

namespace B147

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 174 | 3 => 196 | 4 => 176 | 5 => 182 | 6 => 190 | 7 => 183 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 34 | 3 => 57 | 4 => 86 | 5 => 113 | 6 => 127 | 7 => 136 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 147) (cut r) 147 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 34)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 57)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 57 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 57) (Nat.pow 2 86)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 57 from rfl, show cb 4 = 86 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 57) (Nat.pow 2 86) (Nat.pow 2 113)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 57 from rfl, show cb 4 = 86 from rfl, show cb 5 = 113 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 34) (Nat.pow 2 57) (Nat.pow 2 86) (Nat.pow 2 113) (Nat.pow 2 127)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 34 from rfl, show cb 3 = 57 from rfl, show cb 4 = 86 from rfl, show cb 5 = 113 from rfl, show cb 6 = 127 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_136_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_136_c1 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R5 c rej_147_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_147_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_137_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_137_c1 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_137_c2 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R5 c rej_147_137_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_147_137_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_137_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_138_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_138_c1 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_138_c2 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R5 c rej_147_138_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_147_138_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_138_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_139_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_139_c1 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_139_c2 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R5 c rej_147_139_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_147_139_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_139_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_140_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_140_c1 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_140_c2 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_140_c3 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_147_140_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_140_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c rej_147_140_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_140_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_141_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_141_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_141_c2 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_141_c3 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_147_141_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_141_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c rej_147_141_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_141_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_142_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_142_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_142_c2 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_142_c3 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_142_c4 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_147_142_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_142_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c rej_147_142_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_147_142_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_142_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_143_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_143_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_143_c2 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_143_c3 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_143_c4 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_147_143_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_147_143_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      exact R5 c rej_147_143_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_147_143_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_143_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_144_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_144_c1 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_144_c2 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_144_c3 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_144_c4 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_144_c5 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_147_144_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_147_144_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_144_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      exact R5 c rej_147_144_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_147_144_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_144_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c1 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c2 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c3 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c4 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c5 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_145_c6 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_147_145_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_147_145_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_145_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_147_145_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_145_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        exact R5 c rej_147_145_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_145_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c0 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c1 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c2 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c3 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c4 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c5 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c6 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_147_146_c7 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_147_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 127 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_147_146_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_146_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_147_146_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_146_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_147_146_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_146_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        exact R5 c rej_147_146_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_147_146_c7.out (by omega) (by omega) hf hst

theorem rej_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 147 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 136 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        obtain rfl : a = 136 := by omega
        exact rej_147_136 c hst
      ·
        obtain rfl : a = 137 := by omega
        exact rej_147_137 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        obtain rfl : a = 138 := by omega
        exact rej_147_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact rej_147_139 c hst
        ·
          obtain rfl : a = 140 := by omega
          exact rej_147_140 c hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        obtain rfl : a = 141 := by omega
        exact rej_147_141 c hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_147_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact rej_147_143 c hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        obtain rfl : a = 144 := by omega
        exact rej_147_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact rej_147_145 c hst
        ·
          obtain rfl : a = 146 := by omega
          exact rej_147_146 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 147 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 147) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 147)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_147 c)
    A hA h160 hbA hmaxb hcard

end B147

namespace B148

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 169 | 3 => 197 | 4 => 173 | 5 => 181 | 6 => 189 | 7 => 182 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 32 | 3 => 53 | 4 => 83 | 5 => 109 | 6 => 125 | 7 => 135 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 148) (cut r) 148 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 32)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 32 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 32) (Nat.pow 2 53)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 32 from rfl, show cb 3 = 53 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 32) (Nat.pow 2 53) (Nat.pow 2 83)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 32 from rfl, show cb 3 = 53 from rfl, show cb 4 = 83 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 32) (Nat.pow 2 53) (Nat.pow 2 83) (Nat.pow 2 109)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 32 from rfl, show cb 3 = 53 from rfl, show cb 4 = 83 from rfl, show cb 5 = 109 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 32) (Nat.pow 2 53) (Nat.pow 2 83) (Nat.pow 2 109) (Nat.pow 2 125)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 32 from rfl, show cb 3 = 53 from rfl, show cb 4 = 83 from rfl, show cb 5 = 109 from rfl, show cb 6 = 125 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_135_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_135_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_135_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R5 c rej_148_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_148_135_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_148_135_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c3 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c4 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c5 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c6 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c7 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_136_c8 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_148_136_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_136_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_148_136_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_136_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_148_136_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_136_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_148_136_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c rej_148_136_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_136_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_137_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_137_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_137_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_137_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_148_137_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_148_137_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_148_137_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_148_137_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_138_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_138_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_138_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_138_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_138_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R5 c rej_148_138_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_148_138_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_148_138_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_148_138_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_138_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_139_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_139_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_139_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_139_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_139_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_148_139_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_148_139_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_148_139_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_148_139_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_139_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_136_c0 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_136_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_140_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 109 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c rej_148_140_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_148_140_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_140_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_148_140_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_148_140_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_140_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        obtain rfl : a = 136 := by omega
        exact rej_148_140_136 c hst
      ·
        exact R5 c rej_148_140_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_148_140_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_140_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_141_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_141_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_141_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_141_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_141_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_141_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_148_141_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_148_141_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_141_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c rej_148_141_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_148_141_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_141_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c2 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_136_c0 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 125) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_136_c1 : Holds (levelK K4 (Nat.pow 2 125) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_136_c2 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_142_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 109 ≤ a := h1
  rcases Nat.lt_or_ge a 125 with g | g
  ·
    exact R4 c rej_148_142_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      exact R4 c rej_148_142_136_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c rej_148_142_136_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c3 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c4 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c5 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_142_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c rej_148_142_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_148_142_c2.out (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 136 := by omega
        exact rej_148_142_136 c hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_148_142_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_142_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_148_142_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_142_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c2 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c3 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_143_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R5 c rej_148_143_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_148_143_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_143_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_148_143_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_143_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_148_143_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_143_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_136_c0 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_136_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_144_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 109 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c rej_148_144_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_148_144_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_140_c0 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_140_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_144_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 109 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c rej_148_144_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_148_144_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_144_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c rej_148_144_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c rej_148_144_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_144_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_148_144_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact rej_148_144_136 c hst
        ·
          exact R5 c rej_148_144_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_148_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c rej_148_144_c6.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 140 := by omega
          exact rej_148_144_140 c hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_148_144_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_148_144_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_144_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_145_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_148_145_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_148_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_148_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_145_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_148_145_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_145_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c rej_148_145_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_148_145_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_145_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c9 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c10 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_144_c0 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_144_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_146_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 109 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_148_146_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_148_146_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_146_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_148_146_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c rej_148_146_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_146_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_148_146_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_148_146_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_146_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_148_146_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c rej_148_146_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_146_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_148_146_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_146_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact rej_148_146_144 c hst
        ·
          exact R5 c rej_148_146_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c0 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c1 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c5 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c6 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c7 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_c8 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_146_c0 : Holds (levelK K4 (Nat.pow 2 109) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_148_147_146_c1 : Holds (levelK K4 (Nat.pow 2 144) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_148_147_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 109 ≤ a := h1
  rcases Nat.lt_or_ge a 144 with g | g
  ·
    exact R4 c rej_148_147_146_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_148_147_146_c1.out (by omega) (by omega) hf hst

theorem rej_148_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 125 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 131 with g | g
      ·
        exact R5 c rej_148_147_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_147_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_148_147_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_148_147_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_148_147_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_148_147_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_148_147_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        exact R5 c rej_148_147_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c rej_148_147_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 146 := by omega
          exact rej_148_147_146 c hst

theorem rej_148 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 148 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 135 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        obtain rfl : a = 135 := by omega
        exact rej_148_135 c hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact rej_148_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact rej_148_137 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        obtain rfl : a = 138 := by omega
        exact rej_148_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact rej_148_139 c hst
        ·
          obtain rfl : a = 140 := by omega
          exact rej_148_140 c hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        obtain rfl : a = 141 := by omega
        exact rej_148_141 c hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_148_142 c hst
        ·
          obtain rfl : a = 143 := by omega
          exact rej_148_143 c hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact rej_148_144 c hst
        ·
          obtain rfl : a = 145 := by omega
          exact rej_148_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact rej_148_146 c hst
        ·
          obtain rfl : a = 147 := by omega
          exact rej_148_147 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 148 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 148) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 148)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_148 c)
    A hA h160 hbA hmaxb hcard

end B148

namespace B149

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 168 | 3 => 200 | 4 => 171 | 5 => 177 | 6 => 187 | 7 => 185 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 31 | 3 => 49 | 4 => 81 | 5 => 106 | 6 => 124 | 7 => 133 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 149) (cut r) 149 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 31)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49) (Nat.pow 2 81)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl, show cb 4 = 81 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49) (Nat.pow 2 81) (Nat.pow 2 106)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl, show cb 4 = 81 from rfl, show cb 5 = 106 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 31) (Nat.pow 2 49) (Nat.pow 2 81) (Nat.pow 2 106) (Nat.pow 2 124)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 31 from rfl, show cb 3 = 49 from rfl, show cb 4 = 81 from rfl, show cb 5 = 106 from rfl, show cb 6 = 124 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_133_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_133_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R5 c rej_149_133_c0.out (by omega) (by omega) hf hst
  ·
    exact R5 c rej_149_133_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_134_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_134_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_134_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 129 with g | g
  ·
    exact R5 c rej_149_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_149_134_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_149_134_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_135_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_135_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_135_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R5 c rej_149_135_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_149_135_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_149_135_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_136_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_136_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_136_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    exact R5 c rej_149_136_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_149_136_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_149_136_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_137_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_137_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_137_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_137_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R5 c rej_149_137_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_149_137_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_149_137_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_149_137_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c5 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c6 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c7 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_138_c8 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c rej_149_138_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_138_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_149_138_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_138_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_149_138_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_138_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_149_138_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_149_138_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_138_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_139_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_139_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_139_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_139_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_139_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_139_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      exact R5 c rej_149_139_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_149_139_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_139_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      exact R5 c rej_149_139_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_149_139_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_139_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_140_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_140_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_140_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_140_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_140_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_140_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R5 c rej_149_140_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c rej_149_140_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_140_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      exact R5 c rej_149_140_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_149_140_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_140_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_141_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      exact R5 c rej_149_141_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c rej_149_141_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_141_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_149_141_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_141_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_149_141_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_141_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_142_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_149_142_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_149_142_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_142_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_149_142_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_142_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_149_142_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c rej_149_142_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_142_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c2 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c3 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_143_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_149_143_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_149_143_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_143_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_149_143_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_143_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_149_143_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_143_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c9 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_144_c10 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c rej_149_144_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_144_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_149_144_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_149_144_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_144_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_149_144_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c rej_149_144_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_144_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_149_144_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_149_144_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_144_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c1 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c3 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_145_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_149_145_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_149_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_149_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_145_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_149_145_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_149_145_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c rej_149_145_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_149_145_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_145_c9.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c4 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_143_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_143_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_146_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c rej_149_146_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_149_146_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_146_c10 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_149_146_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c rej_149_146_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_146_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_149_146_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_149_146_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_146_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_149_146_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_149_146_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_146_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        obtain rfl : a = 143 := by omega
        exact rej_149_146_143 c hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c rej_149_146_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_146_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c2 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c5 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_145_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_145_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_147_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c rej_149_147_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_149_147_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_147_c10 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_149_147_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c rej_149_147_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_147_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_149_147_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c rej_149_147_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_147_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_149_147_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_149_147_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_147_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        exact R5 c rej_149_147_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact rej_149_147_145 c hst
        ·
          exact R5 c rej_149_147_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c3 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_c12 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_147_c0 : Holds (levelK K4 (Nat.pow 2 106) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_149_148_147_c1 : Holds (levelK K4 (Nat.pow 2 142) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem rej_149_148_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 106 ≤ a := h1
  rcases Nat.lt_or_ge a 142 with g | g
  ·
    exact R4 c rej_149_148_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_149_148_147_c1.out (by omega) (by omega) hf hst

theorem rej_149_148 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_149_148_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c rej_149_148_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_148_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_149_148_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_148_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c rej_149_148_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_148_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_149_148_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_149_148_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_148_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c rej_149_148_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_149_148_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          exact R5 c rej_149_148_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 147 := by omega
          exact rej_149_148_147 c hst

theorem rej_149 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 149 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 133 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          obtain rfl : a = 133 := by omega
          exact rej_149_133 c hst
        ·
          obtain rfl : a = 134 := by omega
          exact rej_149_134 c hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          obtain rfl : a = 135 := by omega
          exact rej_149_135 c hst
        ·
          obtain rfl : a = 136 := by omega
          exact rej_149_136 c hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          obtain rfl : a = 137 := by omega
          exact rej_149_137 c hst
        ·
          obtain rfl : a = 138 := by omega
          exact rej_149_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact rej_149_139 c hst
        ·
          obtain rfl : a = 140 := by omega
          exact rej_149_140 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact rej_149_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_149_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact rej_149_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact rej_149_144 c hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact rej_149_145 c hst
        ·
          obtain rfl : a = 146 := by omega
          exact rej_149_146 c hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact rej_149_147 c hst
        ·
          obtain rfl : a = 148 := by omega
          exact rej_149_148 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 149 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 149) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 149)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_149 c)
    A hA h160 hbA hmaxb hcard

end B149

namespace B150

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 167 | 3 => 213 | 4 => 170 | 5 => 175 | 6 => 183 | 7 => 182 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 29 | 3 => 47 | 4 => 78 | 5 => 104 | 6 => 124 | 7 => 132 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 150) (cut r) 150 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 29)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47) (Nat.pow 2 78)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 104)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 104 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 29) (Nat.pow 2 47) (Nat.pow 2 78) (Nat.pow 2 104) (Nat.pow 2 124)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 29 from rfl, show cb 3 = 47 from rfl, show cb 4 = 78 from rfl, show cb 5 = 104 from rfl, show cb 6 = 124 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_132_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_132_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_132_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 127 with g | g
  ·
    exact R5 c rej_150_132_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      exact R5 c rej_150_132_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_132_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_133_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_133_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_133_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R5 c rej_150_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_150_133_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_133_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_134_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_134_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_134_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_134_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 130 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_150_134_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_134_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_150_134_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_134_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_135_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_135_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_135_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_135_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      exact R5 c rej_150_135_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_135_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_150_135_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_135_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_136_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_136_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_136_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_136_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_136_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_150_136_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_136_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_150_136_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_150_136_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_136_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_137_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_137_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_137_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_137_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_137_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_150_137_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_150_137_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_150_137_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_150_137_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_137_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_138_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R5 c rej_150_138_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_150_138_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_138_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_150_138_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_138_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_150_138_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_138_c6.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_139_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_139_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_139_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_139_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_139_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_139_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_150_139_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_150_139_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_139_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      exact R5 c rej_150_139_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_150_139_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_139_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c1 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c2 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c5 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c6 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c7 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c8 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_134_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_134_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_140_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 134 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c rej_150_140_134_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_140_134_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c9 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_136_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_136_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_140_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c rej_150_140_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_140_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_c10 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_138_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_138_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_140_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c rej_150_140_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_140_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_139_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_140_139_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_140_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_150_140_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_140_139_c1.out (by omega) (by omega) hf hst

theorem rej_150_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        exact R5 c rej_150_140_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 126 with g | g
        ·
          exact R5 c rej_150_140_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_140_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        rcases Nat.lt_or_ge a 128 with g | g
        ·
          exact R5 c rej_150_140_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_140_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c rej_150_140_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_140_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c rej_150_140_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_140_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact rej_150_140_134 c hst
        ·
          exact R5 c rej_150_140_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact rej_150_140_136 c hst
        ·
          exact R5 c rej_150_140_c10.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact rej_150_140_138 c hst
        ·
          obtain rfl : a = 139 := by omega
          exact rej_150_140_139 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_141_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_141_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_150_141_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_141_140_c1.out (by omega) (by omega) hf hst

theorem rej_150_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_150_141_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_150_141_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_141_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_150_141_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_141_c4.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_150_141_c5.out (by omega) (by omega) hf hst
      ·
        obtain rfl : a = 140 := by omega
        exact rej_150_141_140 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_140_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_142_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c rej_150_142_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_142_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_142_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_150_142_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_142_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_150_142_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c rej_150_142_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_142_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_150_142_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_142_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_150_142_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact rej_150_142_140 c hst
        ·
          exact R5 c rej_150_142_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_140_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_143_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_150_143_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_143_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_143_c8 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c rej_150_143_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_150_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_150_143_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_143_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_150_143_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_143_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact rej_150_143_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_150_143_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_143_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_138_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_138_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_144_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 138 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c rej_150_144_138_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_144_138_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_140_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_144_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c rej_150_144_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_144_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c7 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_142_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_142_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_144_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c rej_150_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_144_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_144_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_150_144_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c rej_150_144_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_144_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_150_144_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_150_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_144_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        obtain rfl : a = 138 := by omega
        exact rej_150_144_138 c hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c rej_150_144_c6.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 140 := by omega
          exact rej_150_144_140 c hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_150_144_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_150_144_142 c hst
        ·
          exact R5 c rej_150_144_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c1 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c2 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c3 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c4 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 121) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_140_c1 : Holds (levelK K4 (Nat.pow 2 121) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_140_c2 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_145_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 121 with g | g
  ·
    exact R4 c rej_150_145_140_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R4 c rej_150_145_140_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c rej_150_145_140_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c5 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c6 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c7 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_145_c8 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_150_145_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_150_145_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_150_145_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_150_145_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_145_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact rej_150_145_140 c hst
      ·
        exact R5 c rej_150_145_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        exact R5 c rej_150_145_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_150_145_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_145_c8.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_140_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_146_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c rej_150_146_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_146_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_142_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 134) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_142_c1 : Holds (levelK K4 (Nat.pow 2 134) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_146_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    exact R4 c rej_150_146_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_146_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_146_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_150_146_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c rej_150_146_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_146_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c rej_150_146_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_146_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_150_146_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_146_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_150_146_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact rej_150_146_140 c hst
        ·
          exact R5 c rej_150_146_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_150_146_142 c hst
        ·
          exact R5 c rej_150_146_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c rej_150_146_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_146_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_147_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_150_147_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_147_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_144_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_144_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_147_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c rej_150_147_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_147_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c9 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_147_c10 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c rej_150_147_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c rej_150_147_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_147_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_150_147_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_150_147_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_147_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        obtain rfl : a = 140 := by omega
        exact rej_150_147_140 c hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_150_147_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_147_c7.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_150_147_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 144 := by omega
          exact rej_150_147_144 c hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c rej_150_147_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_147_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_136_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_136_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_148_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c rej_150_148_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_148_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_140_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_148_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c rej_150_148_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_148_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_144_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_144_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 144) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_148_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 144 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c rej_150_148_144_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_148_144_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c9 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_146_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 133) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_146_c1 : Holds (levelK K4 (Nat.pow 2 133) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_146_c2 : Holds (levelK K4 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_148_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 146 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    exact R4 c rej_150_148_146_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      exact R4 c rej_150_148_146_c1.out (by omega) (by omega) hf hst
    ·
      exact R4 c rej_150_148_146_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_148_c10 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_148 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_150_148_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c rej_150_148_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_148_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c rej_150_148_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_148_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact rej_150_148_136 c hst
        ·
          exact R5 c rej_150_148_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          obtain rfl : a = 140 := by omega
          exact rej_150_148_140 c hst
        ·
          exact R5 c rej_150_148_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          exact R5 c rej_150_148_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_148_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          obtain rfl : a = 144 := by omega
          exact rej_150_148_144 c hst
        ·
          exact R5 c rej_150_148_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact rej_150_148_146 c hst
        ·
          exact R5 c rej_150_148_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c0 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c4 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c5 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_140_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_149_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_150_149_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_149_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c6 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c7 : Holds (levelK K5 (Nat.pow 2 142) (Nat.pow 2 143) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c8 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c10 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c11 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_c12 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_148_c0 : Holds (levelK K4 (Nat.pow 2 104) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_150_149_148_c1 : Holds (levelK K4 (Nat.pow 2 140) (Nat.pow 2 148) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem rej_150_149_148 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 148 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 104 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    exact R4 c rej_150_149_148_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_150_149_148_c1.out (by omega) (by omega) hf hst

theorem rej_150_149 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 124 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 128 with g | g
      ·
        exact R5 c rej_150_149_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c rej_150_149_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_149_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_150_149_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_149_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c rej_150_149_c5.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 140 := by omega
          exact rej_150_149_140 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_150_149_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_149_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_150_149_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_149_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c rej_150_149_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_150_149_c11.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          exact R5 c rej_150_149_c12.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 148 := by omega
          exact rej_150_149_148 c hst

theorem rej_150 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 150 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          obtain rfl : a = 132 := by omega
          exact rej_150_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact rej_150_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact rej_150_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact rej_150_135 c hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact rej_150_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact rej_150_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact rej_150_138 c hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact rej_150_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact rej_150_140 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact rej_150_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_150_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact rej_150_143 c hst
        ·
          obtain rfl : a = 144 := by omega
          exact rej_150_144 c hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          obtain rfl : a = 145 := by omega
          exact rej_150_145 c hst
        ·
          obtain rfl : a = 146 := by omega
          exact rej_150_146 c hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact rej_150_147 c hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            obtain rfl : a = 148 := by omega
            exact rej_150_148 c hst
          ·
            obtain rfl : a = 149 := by omega
            exact rej_150_149 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 150 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 150) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 150)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_150 c)
    A hA h160 hbA hmaxb hcard

end B150

namespace B151

def cut : ℕ → ℕ
  | 1 => 0 | 2 => 165 | 3 => 213 | 4 => 183 | 5 => 177 | 6 => 184 | 7 => 182 | 8 => 178 | _ => 0

def cb : ℕ → ℕ
  | 1 => 0 | 2 => 27 | 3 => 44 | 4 => 74 | 5 => 102 | 6 => 123 | 7 => 132 | 8 => 143 | _ => 0

theorem cut_le (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) : cut r ≤ 512 := by
  interval_cases r <;> decide

theorem cb_le (r : ℕ) (h1 : 1 ≤ r) (h8 : r ≤ 8) : cb r ≤ 160 := by
  interval_cases r <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem cert (r : ℕ) (h1 : 1 ≤ r) (h7 : r ≤ 7) :
    cb r ≤ bellGap 8 (160 - 151) (cut r) 151 (certified St0.stages r (8 - r)) := by
  interval_cases r <;> decide +kernel

noncomputable def K1 : ℕ → ℕ → Bool → Bool := k1 (Nat.pow 2 0)

theorem comp1 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 1 K1 := by
  have h := k1_complete c
  rw [show cb 1 = 0 from rfl] at h
  exact h

theorem R1 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K1 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 1 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp1 c) (k1_mono _) h1 h2 hf hst false))

noncomputable def K2 : ℕ → ℕ → Bool → Bool := k2 (Nat.pow 2 0) (Nat.pow 2 27)

theorem comp2 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 2 K2 := by
  have h := k2_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl] at h
  exact h

theorem R2 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K2 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 2 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp2 c) (k2_mono _ _) h1 h2 hf hst false))

noncomputable def K3 : ℕ → ℕ → Bool → Bool := k3 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 44)

theorem comp3 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 3 K3 := by
  have h := k3_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 44 from rfl] at h
  exact h

theorem R3 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K3 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 3 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp3 c) (k3_mono _ _ _) h1 h2 hf hst false))

noncomputable def K4 : ℕ → ℕ → Bool → Bool := k4 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 44) (Nat.pow 2 74)

theorem comp4 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 4 K4 := by
  have h := k4_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl] at h
  exact h

theorem R4 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K4 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 4 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp4 c) (k4_mono _ _ _ _) h1 h2 hf hst false))

noncomputable def K5 : ℕ → ℕ → Bool → Bool := k5 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 102)

theorem comp5 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 5 K5 := by
  have h := k5_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 102 from rfl] at h
  exact h

theorem R5 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K5 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 5 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp5 c) (k5_mono _ _ _ _ _) h1 h2 hf hst false))

noncomputable def K6 : ℕ → ℕ → Bool → Bool := k6 (Nat.pow 2 0) (Nat.pow 2 27) (Nat.pow 2 44) (Nat.pow 2 74) (Nat.pow 2 102) (Nat.pow 2 123)

theorem comp6 {A : Finset ℕ} (c : Ctx A 160 cb) : Complete A 6 K6 := by
  have h := k6_complete c
  rw [show cb 1 = 0 from rfl, show cb 2 = 27 from rfl, show cb 3 = 44 from rfl, show cb 4 = 74 from rfl, show cb 5 = 102 from rfl, show cb 6 = 123 from rfl] at h
  exact h

theorem R6 {A : Finset ℕ} (c : Ctx A 160 cb) {lo hi a F : ℕ}
    (hch : levelK K6 (Nat.pow 2 lo) (Nat.pow 2 hi) F false = false)
    (h1 : lo ≤ a) (h2 : a < hi) (hf : F.testBit (1450+a) = true)
    (hst : St A 6 a (fcommon F (Nat.pow 2 a))) : False :=
  Bool.false_ne_true (hch.symm.trans (range_true (comp6 c) (k6_mono _ _ _ _ _ _) h1 h2 hf hst false))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_132_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_132_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_132_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 132)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_132 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 132 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 132)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R5 c rej_151_132_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_151_132_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_151_132_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_133_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_133_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_133_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 133)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_133 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 133 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 133)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R5 c rej_151_133_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_151_133_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_151_133_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_134_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_134_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_134_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 134)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_134 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 134 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 134)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 128 with g | g
  ·
    exact R5 c rej_151_134_c0.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      exact R5 c rej_151_134_c1.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_151_134_c2.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_135_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_135_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_135_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_135_c3 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 135)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_135 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 135 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 135)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_151_135_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_151_135_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_151_135_c2.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_151_135_c3.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_136_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_136_c1 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_136_c2 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_136_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_136_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 136 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      exact R5 c rej_151_136_c0.out (by omega) (by omega) hf hst
    ·
      exact R5 c rej_151_136_c1.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      exact R5 c rej_151_136_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        exact R5 c rej_151_136_c3.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_136_c4.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_137_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_137_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_137_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_137_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_137_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_137_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_137 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 137 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 137)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R5 c rej_151_137_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_151_137_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_137_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_151_137_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_151_137_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_137_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_138_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_138_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_138_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_138_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_138_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_138_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_138 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 138 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 138)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 126 with g | g
    ·
      exact R5 c rej_151_138_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        exact R5 c rej_151_138_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_138_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      exact R5 c rej_151_138_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_151_138_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_138_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_139_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_139_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_139_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_139_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_139_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_139_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 139 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 133 with g | g
  ·
    rcases Nat.lt_or_ge a 127 with g | g
    ·
      exact R5 c rej_151_139_c0.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 129 with g | g
      ·
        exact R5 c rej_151_139_c1.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_139_c2.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 135 with g | g
    ·
      exact R5 c rej_151_139_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_151_139_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_139_c5.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_140_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 140 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 134 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_151_140_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_140_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_151_140_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_140_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 138 with g | g
    ·
      rcases Nat.lt_or_ge a 136 with g | g
      ·
        exact R5 c rej_151_140_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_140_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_151_140_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_140_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c6 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_141_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 141 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    rcases Nat.lt_or_ge a 130 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_151_141_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_141_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c rej_151_141_c2.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_141_c3.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 139 with g | g
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        exact R5 c rej_151_141_c4.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_141_c5.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_151_141_c6.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_141_c7.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 124) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c1 : Holds (levelK K5 (Nat.pow 2 124) (Nat.pow 2 125) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c2 : Holds (levelK K5 (Nat.pow 2 125) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c3 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 128) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c4 : Holds (levelK K5 (Nat.pow 2 128) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c5 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c6 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c7 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c8 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c9 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c10 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c11 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c12 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_c13 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_139_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_139_c1 : Holds (levelK K4 (Nat.pow 2 136) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 139)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_142_139 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 139 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 139)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    exact R4 c rej_151_142_139_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_142_139_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_140_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_142_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_151_142_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_142_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_141_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_142_141_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_142_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_151_142_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_142_141_c1.out (by omega) (by omega) hf hst

theorem rej_151_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 142 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    rcases Nat.lt_or_ge a 128 with g | g
    ·
      rcases Nat.lt_or_ge a 125 with g | g
      ·
        rcases Nat.lt_or_ge a 124 with g | g
        ·
          exact R5 c rej_151_142_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c rej_151_142_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c rej_151_142_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 131 with g | g
        ·
          exact R5 c rej_151_142_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 137 with g | g
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c rej_151_142_c8.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_151_142_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c11.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_151_142_c12.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_142_c13.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          obtain rfl : a = 139 := by omega
          exact rej_151_142_139 c hst
        ·
          rcases Nat.lt_or_ge a 141 with g | g
          ·
            obtain rfl : a = 140 := by omega
            exact rej_151_142_140 c hst
          ·
            obtain rfl : a = 141 := by omega
            exact rej_151_142_141 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 126) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c1 : Holds (levelK K5 (Nat.pow 2 126) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c4 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_143_142_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_143_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_151_143_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_143_142_c1.out (by omega) (by omega) hf hst

theorem rej_151_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 143 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 136 with g | g
  ·
    rcases Nat.lt_or_ge a 129 with g | g
    ·
      rcases Nat.lt_or_ge a 126 with g | g
      ·
        exact R5 c rej_151_143_c0.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_143_c1.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 132 with g | g
      ·
        exact R5 c rej_151_143_c2.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c rej_151_143_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_143_c4.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 140 with g | g
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        exact R5 c rej_151_143_c5.out (by omega) (by omega) hf hst
      ·
        exact R5 c rej_151_143_c6.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_151_143_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_151_143_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_143_142 c hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 129) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c2 : Holds (levelK K5 (Nat.pow 2 129) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_142_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_144_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_151_144_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_144_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_144_c10 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_144 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 144 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 144)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_151_144_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 129 with g | g
        ·
          exact R5 c rej_151_144_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_144_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        exact R5 c rej_151_144_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_151_144_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_144_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_151_144_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c rej_151_144_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_144_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        exact R5 c rej_151_144_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_144_142 c hst
        ·
          exact R5 c rej_151_144_c10.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 131) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c3 : Holds (levelK K5 (Nat.pow 2 131) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c9 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_142_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_145_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c rej_151_145_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_145_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c10 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_145_c11 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 145 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    rcases Nat.lt_or_ge a 131 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_151_145_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c rej_151_145_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_145_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 133 with g | g
      ·
        exact R5 c rej_151_145_c3.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          exact R5 c rej_151_145_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_145_c5.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 141 with g | g
    ·
      rcases Nat.lt_or_ge a 139 with g | g
      ·
        exact R5 c rej_151_145_c6.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 140 with g | g
        ·
          exact R5 c rej_151_145_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_145_c8.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_151_145_c9.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_145_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_151_145_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_145_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c4 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c8 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_141_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 139) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_141_c1 : Holds (levelK K4 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_146_141 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 141 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 141)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    exact R4 c rej_151_146_141_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_146_141_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 138) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_142_c1 : Holds (levelK K4 (Nat.pow 2 138) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_146_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 138 with g | g
  ·
    exact R4 c rej_151_146_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_146_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_146_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_146 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 146 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 146)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 139 with g | g
  ·
    rcases Nat.lt_or_ge a 132 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_151_146_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c rej_151_146_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_146_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          exact R5 c rej_151_146_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_146_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_151_146_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_146_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 142 with g | g
    ·
      rcases Nat.lt_or_ge a 140 with g | g
      ·
        exact R5 c rej_151_146_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c rej_151_146_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 141 := by omega
          exact rej_151_146_141 c hst
    ·
      rcases Nat.lt_or_ge a 144 with g | g
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_146_142 c hst
        ·
          exact R5 c rej_151_146_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c rej_151_146_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_146_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 133) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c3 : Holds (levelK K5 (Nat.pow 2 133) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 135) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c5 : Holds (levelK K5 (Nat.pow 2 135) (Nat.pow 2 137) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c6 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_142_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_147_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_151_147_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_147_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_143_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_143_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 143) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_147_143 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 143 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) (Nat.pow 2 143)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c rej_151_147_143_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_147_143_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c9 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c10 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_147_c11 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 147 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 133 with g | g
    ·
      rcases Nat.lt_or_ge a 127 with g | g
      ·
        exact R5 c rej_151_147_c0.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 130 with g | g
        ·
          exact R5 c rej_151_147_c1.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_147_c2.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 135 with g | g
      ·
        rcases Nat.lt_or_ge a 134 with g | g
        ·
          exact R5 c rej_151_147_c3.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_147_c4.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          exact R5 c rej_151_147_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_147_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 143 with g | g
    ·
      rcases Nat.lt_or_ge a 141 with g | g
      ·
        exact R5 c rej_151_147_c7.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_151_147_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_147_142 c hst
    ·
      rcases Nat.lt_or_ge a 145 with g | g
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact rej_151_147_143 c hst
        ·
          exact R5 c rej_151_147_c9.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c rej_151_147_c10.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_147_c11.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_136_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 132) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_136_c1 : Holds (levelK K4 (Nat.pow 2 132) (Nat.pow 2 136) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 136)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_148_136 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 136 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 136)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 132 with g | g
  ·
    exact R4 c rej_151_148_136_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_148_136_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c5 : Holds (levelK K5 (Nat.pow 2 137) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c7 : Holds (levelK K5 (Nat.pow 2 140) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_142_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_148_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_151_148_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_148_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_145_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 131) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_145_c1 : Holds (levelK K4 (Nat.pow 2 131) (Nat.pow 2 145) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_148_145 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 145 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) (Nat.pow 2 145)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 131 with g | g
  ·
    exact R4 c rej_151_148_145_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_148_145_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c11 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_148_c12 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_148 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 148 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 148)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 140 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c rej_151_148_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_148_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c rej_151_148_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_148_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 137 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_151_148_c4.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 136 := by omega
          exact rej_151_148_136 c hst
      ·
        rcases Nat.lt_or_ge a 138 with g | g
        ·
          exact R5 c rej_151_148_c5.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_148_c6.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 144 with g | g
    ·
      rcases Nat.lt_or_ge a 142 with g | g
      ·
        rcases Nat.lt_or_ge a 141 with g | g
        ·
          exact R5 c rej_151_148_c7.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_148_c8.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 143 with g | g
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_148_142 c hst
        ·
          exact R5 c rej_151_148_c9.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 146 with g | g
      ·
        rcases Nat.lt_or_ge a 145 with g | g
        ·
          exact R5 c rej_151_148_c10.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 145 := by omega
          exact rej_151_148_145 c hst
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          exact R5 c rej_151_148_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_148_c12.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 141) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_142_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_149_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_151_149_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_149_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c12 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_147_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 141) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_147_c1 : Holds (levelK K4 (Nat.pow 2 141) (Nat.pow 2 147) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_149_147 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 147 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) (Nat.pow 2 147)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    exact R4 c rej_151_149_147_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_149_147_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_149_c13 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_149 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 149 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c rej_151_149_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_149_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c rej_151_149_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_149_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_151_149_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_149_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c rej_151_149_c6.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_149_c7.out (by omega) (by omega) hf hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_151_149_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_149_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_151_149_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_149_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c rej_151_149_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_149_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          obtain rfl : a = 147 := by omega
          exact rej_151_149_147 c hst
        ·
          exact R5 c rej_151_149_c13.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c0 : Holds (levelK K5 (Nat.pow 2 123) (Nat.pow 2 127) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c1 : Holds (levelK K5 (Nat.pow 2 127) (Nat.pow 2 130) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c2 : Holds (levelK K5 (Nat.pow 2 130) (Nat.pow 2 132) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c3 : Holds (levelK K5 (Nat.pow 2 132) (Nat.pow 2 134) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c4 : Holds (levelK K5 (Nat.pow 2 134) (Nat.pow 2 136) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c5 : Holds (levelK K5 (Nat.pow 2 136) (Nat.pow 2 138) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c6 : Holds (levelK K5 (Nat.pow 2 138) (Nat.pow 2 139) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c7 : Holds (levelK K5 (Nat.pow 2 139) (Nat.pow 2 140) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_140_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 135) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_140_c1 : Holds (levelK K4 (Nat.pow 2 135) (Nat.pow 2 140) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 140)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_150_140 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 140 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 140)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 135 with g | g
  ·
    exact R4 c rej_151_150_140_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_150_140_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c8 : Holds (levelK K5 (Nat.pow 2 141) (Nat.pow 2 142) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_142_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_142_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 142) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_150_142 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 142 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 142)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_151_150_142_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_150_142_c1.out (by omega) (by omega) hf hst

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c9 : Holds (levelK K5 (Nat.pow 2 143) (Nat.pow 2 144) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c10 : Holds (levelK K5 (Nat.pow 2 144) (Nat.pow 2 145) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c11 : Holds (levelK K5 (Nat.pow 2 145) (Nat.pow 2 146) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c12 : Holds (levelK K5 (Nat.pow 2 146) (Nat.pow 2 147) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c13 : Holds (levelK K5 (Nat.pow 2 147) (Nat.pow 2 148) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_c14 : Holds (levelK K5 (Nat.pow 2 148) (Nat.pow 2 149) (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_149_c0 : Holds (levelK K4 (Nat.pow 2 102) (Nat.pow 2 137) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def rej_151_150_149_c1 : Holds (levelK K4 (Nat.pow 2 137) (Nat.pow 2 149) (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) false = false) := ⟨by decide +kernel⟩

theorem rej_151_150_149 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 5 149 (fcommon (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) (Nat.pow 2 149)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 102 ≤ a := h1
  rcases Nat.lt_or_ge a 137 with g | g
  ·
    exact R4 c rej_151_150_149_c0.out (by omega) (by omega) hf hst
  ·
    exact R4 c rej_151_150_149_c1.out (by omega) (by omega) hf hst

theorem rej_151_150 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 6 150 (fcommon (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) (Nat.pow 2 150)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 123 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 134 with g | g
    ·
      rcases Nat.lt_or_ge a 130 with g | g
      ·
        rcases Nat.lt_or_ge a 127 with g | g
        ·
          exact R5 c rej_151_150_c0.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_150_c1.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 132 with g | g
        ·
          exact R5 c rej_151_150_c2.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_150_c3.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 136 with g | g
        ·
          exact R5 c rej_151_150_c4.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_150_c5.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          exact R5 c rej_151_150_c6.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            exact R5 c rej_151_150_c7.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 140 := by omega
            exact rej_151_150_140 c hst
  ·
    rcases Nat.lt_or_ge a 145 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          exact R5 c rej_151_150_c8.out (by omega) (by omega) hf hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_150_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          exact R5 c rej_151_150_c9.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_150_c10.out (by omega) (by omega) hf hst
    ·
      rcases Nat.lt_or_ge a 147 with g | g
      ·
        rcases Nat.lt_or_ge a 146 with g | g
        ·
          exact R5 c rej_151_150_c11.out (by omega) (by omega) hf hst
        ·
          exact R5 c rej_151_150_c12.out (by omega) (by omega) hf hst
      ·
        rcases Nat.lt_or_ge a 148 with g | g
        ·
          exact R5 c rej_151_150_c13.out (by omega) (by omega) hf hst
        ·
          rcases Nat.lt_or_ge a 149 with g | g
          ·
            exact R5 c rej_151_150_c14.out (by omega) (by omega) hf hst
          ·
            obtain rfl : a = 149 := by omega
            exact rej_151_150_149 c hst

theorem rej_151 {A : Finset ℕ} (c : Ctx A 160 cb) : ¬ St A 7 151 (fcommon (fcommon F0 (Nat.pow 2 160)) (Nat.pow 2 151)) := by
  intro h
  obtain ⟨a,h1,h2,hf,hst⟩ := st_step c (by decide) h
  have h1 : 132 ≤ a := h1
  rcases Nat.lt_or_ge a 141 with g | g
  ·
    rcases Nat.lt_or_ge a 136 with g | g
    ·
      rcases Nat.lt_or_ge a 134 with g | g
      ·
        rcases Nat.lt_or_ge a 133 with g | g
        ·
          obtain rfl : a = 132 := by omega
          exact rej_151_132 c hst
        ·
          obtain rfl : a = 133 := by omega
          exact rej_151_133 c hst
      ·
        rcases Nat.lt_or_ge a 135 with g | g
        ·
          obtain rfl : a = 134 := by omega
          exact rej_151_134 c hst
        ·
          obtain rfl : a = 135 := by omega
          exact rej_151_135 c hst
    ·
      rcases Nat.lt_or_ge a 138 with g | g
      ·
        rcases Nat.lt_or_ge a 137 with g | g
        ·
          obtain rfl : a = 136 := by omega
          exact rej_151_136 c hst
        ·
          obtain rfl : a = 137 := by omega
          exact rej_151_137 c hst
      ·
        rcases Nat.lt_or_ge a 139 with g | g
        ·
          obtain rfl : a = 138 := by omega
          exact rej_151_138 c hst
        ·
          rcases Nat.lt_or_ge a 140 with g | g
          ·
            obtain rfl : a = 139 := by omega
            exact rej_151_139 c hst
          ·
            obtain rfl : a = 140 := by omega
            exact rej_151_140 c hst
  ·
    rcases Nat.lt_or_ge a 146 with g | g
    ·
      rcases Nat.lt_or_ge a 143 with g | g
      ·
        rcases Nat.lt_or_ge a 142 with g | g
        ·
          obtain rfl : a = 141 := by omega
          exact rej_151_141 c hst
        ·
          obtain rfl : a = 142 := by omega
          exact rej_151_142 c hst
      ·
        rcases Nat.lt_or_ge a 144 with g | g
        ·
          obtain rfl : a = 143 := by omega
          exact rej_151_143 c hst
        ·
          rcases Nat.lt_or_ge a 145 with g | g
          ·
            obtain rfl : a = 144 := by omega
            exact rej_151_144 c hst
          ·
            obtain rfl : a = 145 := by omega
            exact rej_151_145 c hst
    ·
      rcases Nat.lt_or_ge a 148 with g | g
      ·
        rcases Nat.lt_or_ge a 147 with g | g
        ·
          obtain rfl : a = 146 := by omega
          exact rej_151_146 c hst
        ·
          obtain rfl : a = 147 := by omega
          exact rej_151_147 c hst
      ·
        rcases Nat.lt_or_ge a 149 with g | g
        ·
          obtain rfl : a = 148 := by omega
          exact rej_151_148 c hst
        ·
          rcases Nat.lt_or_ge a 150 with g | g
          ·
            obtain rfl : a = 149 := by omega
            exact rej_151_149 c hst
          ·
            obtain rfl : a = 150 := by omega
            exact rej_151_150 c hst

theorem slice (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 160) (h160 : 160 ∈ A) (hbA : 151 ∈ A)
    (hmaxb : ∀ y ∈ A.erase 160, y ≤ 151) (hcard : A.card = 9) :
    ∃ S ⊆ A, ∃ T ⊆ A, S ≠ T ∧ S.sum id = T.sum id :=
  slice_fixed_b (st := St0.stages) (cut := cut) (cb := cb) (b := 151)
    (by decide) (by decide) rfl cb_le cut_le St0.verified cert (fun _ c => rej_151 c)
    A hA h160 hbA hmaxb hcard

end B151

end OMA.SumDistinct9

theorem OMA.solution : OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro A hA h160 hle hcard _ _ _
  by_contra hno
  obtain ⟨b, hb1, hb2, hbA, hmaxb⟩ := OMA.SumDistinct9.second_largest_160 A hA h160 hcard hno
  have hble : b ≤ 151 := hle b (Finset.mem_erase.mpr ⟨by omega, hbA⟩)
  interval_cases b
  · exact hno (OMA.SumDistinct9.B143.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B144.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B145.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B146.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B147.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B148.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B149.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B150.slice A hA h160 hbA hmaxb hcard)
  · exact hno (OMA.SumDistinct9.B151.slice A hA h160 hbA hmaxb hcard)
