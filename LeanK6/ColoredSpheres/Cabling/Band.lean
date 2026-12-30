/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.ColoredSpheres.Cabling.Twisted
public import Mathlib.GroupTheory.NoncommCoprod

@[expose] public section

/-! §4.2. Clutching with smaller spheres. A sphere with marks at the cuts
`β 0 < ... < β t` of a larger cyclic list is obtained by joining trivalent
components. The homomorphism of the groups sends the twist about each
interval to the twist about the interval between the corresponding cuts.
It is built from the elementary steps: double one mark, or adjoin a mark
at one of the two ends. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Equiv

variable {m r : ℕ}

theorem place_pure {b : Disk m} (h : b ∈ ordered m) : place m b = 1 := by
  have le : ordered m ≤ (place m).ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,MonoidHom.mem_ker,map_pow]
    by_cases hi : i+1 < m
    · rw [place_gen hi,pow_two,swap_mul_self]
    · rw [(relations m).small i (by omega),map_one,one_pow]
  exact MonoidHom.mem_ker.mp (le h)

theorem cable_conj (j : ℕ) (g : Disk m) {x : Disk m} (h : place m x = 1) :
    cable j (g*x*g⁻¹) = cable j g * cable ((place m g)⁻¹ j) x * (cable j g)⁻¹ := by
  rw [cable_mul,cable_mul,map_mul,h,mul_one,cable_inv]
  rw [show (place m g) ((place m g)⁻¹ j) = j from (place m g).apply_symm_apply j]

theorem cable_pure (j : ℕ) {b : Disk m} (h : b ∈ ordered m) :
    cable j b ∈ ordered (m+1) := by
  have square (i j : ℕ) : cable j (gen m i ^ 2) ∈ ordered (m+1) := by
    by_cases hi : i+2 ≤ m
    · rw [← twist_two]
      rcases lt_or_ge j i with hj|hj
      · rw [cable_twist_low hi hj]; exact twist_pure _ _ _
      · rcases lt_or_ge j (i+2) with hj'|hj'
        · rw [eq_mul_inv_of_mul_eq (cable_twist_mid hi hj hj')]
          exact (ordered (m+1)).mul_mem (twist_pure _ _ _) ((ordered (m+1)).inv_mem (gen_sq j))
        · rw [cable_twist_high hi hj']; exact twist_pure _ _ _
    · rw [(relations m).small i (by omega),one_pow,cable_one]
      exact (ordered (m+1)).one_mem
  change b ∈ Subgroup.closure (Group.conjugatesOfSet (squares m)) at h
  induction h using Subgroup.closure_induction generalizing j with
  | mem x hx =>
    obtain ⟨_,⟨i,rfl⟩,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    rw [cable_conj j g (place_pure (gen_sq i))]
    exact (orderedNormal (m := m+1)).conj_mem _ (square i _) _
  | one => rw [cable_one]; exact (ordered (m+1)).one_mem
  | mul x y _ _ hx hy =>
    rw [cable_mul]
    exact (ordered (m+1)).mul_mem (hx _) (hy _)
  | inv x _ hx =>
    rw [cable_inv]
    exact (ordered (m+1)).inv_mem (hx _)

section Double
variable (j : Fin m)

def strandPair : ordered (m+1) := ⟨gen (m+1) j.val ^ 2,gen_sq j.val⟩

def doublePure : ordered m →* ordered (m+1) where
  toFun b := ⟨cable j.val b.val,cable_pure _ b.property⟩
  map_one' := Subtype.ext (cable_one _)
  map_mul' a b := Subtype.ext (by
    change cable j.val (a.val*b.val) = cable j.val a.val * cable j.val b.val
    rw [cable_mul,place_pure a.property]
    rfl)

/-- A turn of the frame of the doubled mark turns the small disk. -/
def doubleTurn : Torus.Wind (Fin m) →* ordered (m+1) :=
  (zpowersHom _ (strandPair j)⁻¹).comp (Pi.evalMonoidHom _ j)

theorem doubleTurn_apply (z : Torus.Wind (Fin m)) :
    doubleTurn j z = (strandPair j)⁻¹ ^ (z j).toAdd := rfl

theorem double_commute (b : ordered m) (z : Torus.Wind (Fin m)) :
    Commute (doublePure j b) (doubleTurn j z) := by
  have h : Commute (doublePure j b) (strandPair j) := by
    apply Subtype.ext
    have e := cable_inner b.val j.val
    rw [place_pure b.property] at e
    exact (show Commute (cable j.val b.val) (gen (m+1) j.val) from e).pow_right 2
  exact h.inv_right.zpow_right _

def merge (k : Fin (m+1)) : Fin m :=
  ⟨if k.val ≤ j.val then k.val else k.val-1,by split_ifs <;> omega⟩

def copyFrames : Torus.Wind (Fin m) →* Torus.Wind (Fin (m+1)) where
  toFun z k := z (merge j k)
  map_one' := rfl
  map_mul' _ _ := rfl

def double : Motion m →* Motion (m+1) :=
  ((doublePure j).noncommCoprod (doubleTurn j) (double_commute j)).prod
    ((copyFrames j).comp (MonoidHom.snd _ _))

theorem double_apply (b : ordered m) (z : Torus.Wind (Fin m)) :
    double j (b,z) = (doublePure j b * doubleTurn j z,copyFrames j z) := rfl

theorem double_power (x : Motion m) (h : x ∈ turning m) :
    ((QuotientGroup.mk' _ : Motion (m+1) →* Twisted (m+1) r) (double j x)) ^ r = 1 := by
  rcases h with ⟨b,⟨g,l,t,hl,e⟩,rfl⟩|⟨i,rfl⟩
  · rw [double_apply,map_one,map_one,mul_one]
    let i := (place m g)⁻¹ j.val
    have conj : cable j.val b.val = cable j.val g * cable i (twist m l t) * (cable j.val g)⁻¹ := by
      rw [e,cable_conj _ _ (place_pure (twist_pure _ _ _))]
    have direct {l' t' : ℕ} (h' : l'+t' ≤ m+1) (eq : cable i (twist m l t) = twist (m+1) l' t') :
        ((QuotientGroup.mk' _ : Motion (m+1) →* Twisted (m+1) r) (doublePure j b,1)) ^ r = 1 :=
      round_power ⟨cable j.val g,l',t',h',conj.trans (by rw [eq])⟩
    rcases lt_or_ge i l with hi|hi
    · exact direct (by omega) (cable_twist_low hl hi)
    rcases lt_or_ge i (l+t) with hi'|hi'
    · let G := cable j.val g
      let u : ordered (m+1) := ⟨G * twist (m+1) l (t+1) * G⁻¹,
        (orderedNormal (m := m+1)).conj_mem _ (twist_pure _ _ _) _⟩
      let v : ordered (m+1) := ⟨G * twist (m+1) i 2 * G⁻¹,
        (orderedNormal (m := m+1)).conj_mem _ (twist_pure _ _ _) _⟩
      have hu : u ∈ round (m+1) := ⟨G,l,t+1,by omega,rfl⟩
      have hv : v ∈ round (m+1) := ⟨G,i,2,by omega,rfl⟩
      have c : Commute u v := by
        apply Subtype.ext
        have n := nested (m := m+1) (l := l) (t := t+1) (i := i) (j := 2)
          (by omega) hi (by omega)
        change G * twist (m+1) l (t+1) * G⁻¹ * (G * twist (m+1) i 2 * G⁻¹) =
          G * twist (m+1) i 2 * G⁻¹ * (G * twist (m+1) l (t+1) * G⁻¹)
        simp only [mul_assoc,inv_mul_cancel_left]
        rw [← mul_assoc (twist (m+1) l (t+1)),n.eq]
        simp only [mul_assoc]
      have eq : doublePure j b = u*v⁻¹ := by
        apply Subtype.ext
        change cable j.val b.val = G * twist (m+1) l (t+1) * G⁻¹ * (G * twist (m+1) i 2 * G⁻¹)⁻¹
        rw [conj,eq_mul_inv_of_mul_eq (cable_twist_mid hl hi hi'),twist_two]
        simp only [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
        rfl
      have q : ((u*v⁻¹,1) : Motion (m+1)) = (u,1)*(v,1)⁻¹ := rfl
      have c' : Commute ((QuotientGroup.mk' _ : Motion (m+1) →* Twisted (m+1) r) (u,1))
          ((QuotientGroup.mk' _ : Motion (m+1) →* Twisted (m+1) r) (v,1)) :=
        Commute.map (Prod.commute_iff.mpr ⟨c,Commute.all _ _⟩) _
      rw [eq,q,map_mul,map_inv,c'.inv_right.mul_pow,inv_pow,round_power hu,round_power hv,
        inv_one,mul_one]
    · exact direct (by omega) (cable_twist_high hl hi')
  · rw [double_apply,map_one,one_mul,Cable.split,((wind_commute _ _).symm).mul_pow,
      Cable.wind_power,mul_one]
    have hs : strandPair j ∈ round (m+1) :=
      ⟨1,j.val,2,by omega,by rw [one_mul,inv_one,mul_one,twist_two]; rfl⟩
    let f : ordered (m+1) →* Twisted (m+1) r :=
      (QuotientGroup.mk' _).comp (MonoidHom.inl _ _)
    change f (doubleTurn j (Torus.axis i)) ^ r = 1
    have hf : f (strandPair j) ^ r = 1 := round_power hs
    rw [doubleTurn_apply,map_zpow,map_inv,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,
      zpow_natCast,inv_pow,hf,inv_one,one_zpow]

theorem double_geo {a b : ℕ} (h : a < b) (hb : b ≤ m) :
    double j (geoMotion m a b) =
      geoMotion (m+1) (if a ≤ j.val then a else a+1) (if b ≤ j.val then b else b+1) := by
  rw [geoMotion,double_apply]
  apply Prod.ext
  · apply Subtype.ext
    change cable j.val (twist m a (b-a)) *
      ((strandPair j)⁻¹ ^ (span m a b j).toAdd : ordered (m+1)).val = twist (m+1) _ _
    unfold span
    by_cases ha : a ≤ j.val
    · by_cases hj : b ≤ j.val
      · rw [ite_eq_left ha,ite_eq_left hj,ite_eq_right (by omega),
          cable_twist_high (by omega) (by omega)]
        simp
      · rw [ite_eq_left ha,ite_eq_right hj,ite_eq_left (by omega)]
        have e := cable_twist_mid (m := m) (l := a) (t := b-a) (j := j.val)
          (by omega) ha (by omega)
        rw [show b+1-a = b-a+1 by omega,← e]
        simp [strandPair]
    · rw [ite_eq_right ha,ite_eq_right (show ¬b ≤ j.val by omega),ite_eq_right (by omega),
        cable_twist_low (by omega) (by omega),show b+1-(a+1) = b-a by omega]
      simp
  · funext k
    change span m a b (merge j k) = span (m+1) _ _ k
    unfold span merge
    dsimp only
    congr 1
    apply propext
    split_ifs <;> omega

end Double

section Ends
variable (m)

def padFrames : Torus.Wind (Fin m) →* Torus.Wind (Fin (m+1)) where
  toFun z k := if h : k.val < m then z ⟨k.val,h⟩ else 1
  map_one' := by funext k; split_ifs <;> rfl
  map_mul' x y := by
    funext k
    change (if h : k.val < m then (x*y) ⟨k.val,h⟩ else 1) =
      (if h : k.val < m then x ⟨k.val,h⟩ else 1) * (if h : k.val < m then y ⟨k.val,h⟩ else 1)
    split_ifs
    · rfl
    · rw [one_mul]

def upFrames : Torus.Wind (Fin m) →* Torus.Wind (Fin (m+1)) where
  toFun z k := if h : 0 < k.val then z ⟨k.val-1,by omega⟩ else 1
  map_one' := by funext k; split_ifs <;> rfl
  map_mul' x y := by
    funext k
    change (if h : 0 < k.val then (x*y) ⟨k.val-1,by omega⟩ else 1) =
      (if h : 0 < k.val then x ⟨k.val-1,by omega⟩ else 1) *
        (if h : 0 < k.val then y ⟨k.val-1,by omega⟩ else 1)
    split_ifs
    · rfl
    · rw [one_mul]

theorem pure_map (f : Disk m →* Disk (m+1))
    (h : ∀ i, f (gen m i) ^ 2 ∈ ordered (m+1)) {b : Disk m} (hb : b ∈ ordered m) :
    f b ∈ ordered (m+1) := by
  have le : ordered m ≤ (ordered (m+1)).comap f := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i,rfl⟩
    change f (gen m i ^ 2) ∈ ordered (m+1)
    rw [map_pow]
    exact h i
  exact le hb

def padPure : ordered m →* ordered (m+1) :=
  ((pad (Nat.le_succ m)).comp (ordered m).subtype).codRestrict _ (fun b =>
    pure_map m (pad (Nat.le_succ m)) (fun i => by
      by_cases h : i+1 < m
      · rw [pad_gen _ i h]; exact gen_sq i
      · rw [(relations m).small i (by omega),map_one,one_pow]
        exact (ordered (m+1)).one_mem) b.property)

def upPure : ordered m →* ordered (m+1) :=
  ((up m).comp (ordered m).subtype).codRestrict _ (fun b =>
    pure_map m (up m) (fun i => by rw [up_gen]; exact gen_sq _) b.property)

def adjoinLast : Motion m →* Motion (m+1) := (padPure m).prodMap (padFrames m)
def adjoinFirst : Motion m →* Motion (m+1) := (upPure m).prodMap (upFrames m)

variable {m}

theorem last_power (x : Motion m) (h : x ∈ turning m) :
    ((QuotientGroup.mk' _ : Motion (m+1) →* Twisted (m+1) r) (adjoinLast m x)) ^ r = 1 := by
  rcases h with ⟨b,⟨g,l,t,hl,e⟩,rfl⟩|⟨i,rfl⟩
  · change (QuotientGroup.mk' _ (padPure m b,padFrames m 1) : Twisted (m+1) r) ^ r = 1
    rw [map_one]
    refine round_power ⟨pad (Nat.le_succ m) g,l,t,by omega,?_⟩
    change pad (Nat.le_succ m) b.val = _
    rw [e,map_mul,map_mul,map_inv,pad_twist _ _ _ hl]
  · change (QuotientGroup.mk' _ (padPure m 1,padFrames m (Torus.axis i)) : Twisted (m+1) r) ^ r = 1
    rw [map_one]
    exact Cable.wind_power _

theorem first_power (x : Motion m) (h : x ∈ turning m) :
    ((QuotientGroup.mk' _ : Motion (m+1) →* Twisted (m+1) r) (adjoinFirst m x)) ^ r = 1 := by
  rcases h with ⟨b,⟨g,l,t,hl,e⟩,rfl⟩|⟨i,rfl⟩
  · change (QuotientGroup.mk' _ (upPure m b,upFrames m 1) : Twisted (m+1) r) ^ r = 1
    rw [map_one]
    refine round_power ⟨up m g,l+1,t,by omega,?_⟩
    change up m b.val = _
    rw [e,map_mul,map_mul,map_inv,up_twist]
  · change (QuotientGroup.mk' _ (upPure m 1,upFrames m (Torus.axis i)) : Twisted (m+1) r) ^ r = 1
    rw [map_one]
    exact Cable.wind_power _

theorem last_geo {a b : ℕ} (h : a < b) (hb : b ≤ m) :
    adjoinLast m (geoMotion m a b) = geoMotion (m+1) a b := by
  apply Prod.ext
  · apply Subtype.ext
    exact pad_twist (Nat.le_succ m) _ _ (by omega)
  · funext k
    change (if h : k.val < m then span m a b ⟨k.val,h⟩ else 1) = span (m+1) a b k
    unfold span
    split_ifs <;> first | rfl | omega

theorem first_geo {a b : ℕ} (h : a < b) :
    adjoinFirst m (geoMotion m a b) = geoMotion (m+1) (a+1) (b+1) := by
  apply Prod.ext
  · apply Subtype.ext
    change up m (twist m a (b-a)) = twist (m+1) (a+1) (b+1-(a+1))
    rw [up_twist,show b+1-(a+1) = b-a by omega]
  · funext k
    change (if h : 0 < k.val then span m a b ⟨k.val-1,by omega⟩ else 1) = span (m+1) (a+1) (b+1) k
    unfold span
    dsimp only
    split_ifs <;> first | rfl | omega

end Ends

/-- Leave out the cut `s` of the larger disk. -/
def skip (s a : ℕ) : ℕ := if a < s then a else a+1

theorem exists_face {s : ℕ} (hs : s ≤ m+1) :
    ∃ f : Twisted m r →* Twisted (m+1) r, ∀ a b, a < b → b ≤ m →
      f (geo r m a b) = geo r (m+1) (skip s a) (skip s b) := by
  rcases Nat.eq_zero_or_pos s with rfl|h
  · refine ⟨Twisted.lift ((QuotientGroup.mk' _).comp (adjoinFirst m)) first_power,?_⟩
    intro a b hab _
    change QuotientGroup.mk' _ (adjoinFirst m (geoMotion m a b)) = _
    rw [first_geo hab]
    rfl
  by_cases e : s = m+1
  · subst s
    refine ⟨Twisted.lift ((QuotientGroup.mk' _).comp (adjoinLast m)) last_power,?_⟩
    intro a b hab hb
    change QuotientGroup.mk' _ (adjoinLast m (geoMotion m a b)) = _
    rw [last_geo hab hb,skip,skip,ite_eq_left (by omega),ite_eq_left (by omega)]
    rfl
  · let j : Fin m := ⟨s-1,by omega⟩
    refine ⟨Twisted.lift ((QuotientGroup.mk' _).comp (double j)) (double_power j),?_⟩
    intro a b hab hb
    change QuotientGroup.mk' _ (double j (geoMotion m a b)) = _
    have k (x : ℕ) : (if x ≤ j.val then x else x+1) = skip s x := by
      unfold skip
      change (if x ≤ s-1 then x else x+1) = _
      split_ifs <;> omega
    rw [double_geo j hab hb,k,k]
    rfl

/-- The increasing list of cuts of the larger disk at the ends of the
blocks which replace the marks. -/
structure Cuts (β : ℕ → ℕ) (t n : ℕ) : Prop where
  mono : ∀ a b, a < b → b ≤ t → β a < β b
  last : β t ≤ n

theorem Cuts.le {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t) :
    β a ≤ β b := by
  rcases Nat.eq_or_lt_of_le hab with rfl|hab
  · exact le_rfl
  · exact (h.mono a b hab hb).le

theorem Cuts.self_le {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) {a : ℕ} (ha : a ≤ t) : a ≤ β a := by
  induction a with
  | zero => omega
  | succ a ih => have := h.mono a (a+1) (by omega) ha; have := ih (by omega); omega

theorem Cuts.size {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) : t ≤ n :=
  (h.self_le le_rfl).trans h.last

/-- A list which misses a cut of the larger disk comes from the disk with
that cut left out. -/
theorem Cuts.exists_skip {β : ℕ → ℕ} {t d : ℕ} (h : Cuts β t (t+d+1)) :
    ∃ s, s ≤ t+d+1 ∧ ∃ β' : ℕ → ℕ, Cuts β' t (t+d) ∧ ∀ a, a ≤ t → skip s (β' a) = β a := by
  obtain ⟨s,hs,miss⟩ : ∃ s ≤ t+d+1, ∀ a ≤ t, β a ≠ s := by
    by_cases e : ∃ a ≤ t, β a ≠ a
    · classical
      let s := Nat.find e
      have hs := Nat.find_spec e
      have below (a) (ha : a < s) : β a = a := by
        by_contra ne
        have : a ≤ t := by have := hs.1; change s ≤ t at this; omega
        exact Nat.find_min e ha ⟨this,ne⟩
      have above : s < β s := lt_of_le_of_ne (h.self_le hs.1) (Ne.symm hs.2)
      refine ⟨s,by have := hs.1; change s ≤ t at this; omega,?_⟩
      intro a ha
      rcases lt_or_ge a s with l|l
      · rw [below a l]; omega
      · have := h.le l ha
        omega
    · push_neg at e
      refine ⟨t+d+1,le_rfl,?_⟩
      intro a ha
      rw [e a ha]
      omega
  refine ⟨s,hs,fun a => if β a < s then β a else β a-1,⟨?_,?_⟩,?_⟩
  · intro a b hab hb
    have h₁ := h.mono a b hab hb
    have h₂ := miss a (by omega)
    have h₃ := miss b hb
    split_ifs <;> omega
  · have h₁ := h.last
    have h₂ := miss t le_rfl
    split_ifs <;> omega
  · intro a ha
    have := miss a ha
    dsimp only [skip]
    split_ifs <;> omega

theorem Cuts.fixed {β : ℕ → ℕ} {t : ℕ} (h : Cuts β t t) (a : ℕ) (ha : a ≤ t) : β a = a := by
  have key : ∀ k, k ≤ t → β (t-k)+k ≤ t := by
    intro k
    induction k with
    | zero => intro _; exact h.last
    | succ k ih =>
      intro hk
      have := h.mono (t-(k+1)) (t-k) (by omega) (by omega)
      have := ih (by omega)
      omega
  have := key (t-a) (by omega)
  rw [show t-(t-a) = a by omega] at this
  have := h.self_le ha
  omega

theorem exists_band {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) :
    ∃ f : Twisted t r →* Twisted n r, ∀ a b, a < b → b ≤ t →
      f (geo r t a b) = geo r n (β a) (β b) := by
  obtain ⟨d,rfl⟩ : ∃ d, n = t+d := ⟨n-t,by have := h.size; omega⟩
  induction d generalizing β with
  | zero =>
    refine ⟨MonoidHom.id _,?_⟩
    intro a b hab hb
    rw [h.fixed a (by omega),h.fixed b hb]
    rfl
  | succ d ih =>
    obtain ⟨s,hs,β',h',back⟩ := h.exists_skip
    obtain ⟨f,hf⟩ := ih h'
    obtain ⟨g,hg⟩ := exists_face (m := t+d) (r := r) hs
    refine ⟨g.comp f,?_⟩
    intro a b hab hb
    rw [MonoidHom.comp_apply,hf a b hab hb,
      hg _ _ (h'.mono a b hab hb) ((h'.le hb le_rfl).trans h'.last),back a (by omega),back b hb]
    rfl

/-- The clutching homomorphism for an increasing list of cuts. -/
def band (r : ℕ) {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) : Twisted t r →* Twisted n r :=
  (exists_band h).choose

theorem band_geo {β : ℕ → ℕ} {t n : ℕ} (h : Cuts β t n) {a b : ℕ} (hab : a < b) (hb : b ≤ t) :
    band r h (geo r t a b) = geo r n (β a) (β b) :=
  (exists_band h).choose_spec a b hab hb

/-- Clutching is compatible with refinement of the tree. -/
theorem band_comp {β γ : ℕ → ℕ} {t n u : ℕ} (h : Cuts β t n) (k : Cuts γ n u)
    (hk : Cuts (γ ∘ β) t u) : (band r k).comp (band r h) = band r hk := by
  apply hom_ext
  intro a b hab hb
  rw [MonoidHom.comp_apply,band_geo h hab hb,band_geo hk hab hb,
    band_geo k (h.mono a b hab hb) ((h.le hb le_rfl).trans h.last)]
  rfl

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
