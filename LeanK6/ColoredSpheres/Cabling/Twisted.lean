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

public import LeanK6.ColoredSpheres.Cabling.Interval
public import LeanK6.ColoredSpheres.RibbonOperators.Chords
public import LeanK6.ColoredSpheres.RelativeHomology.Ordered
public import LeanK6.Rigidity.Cohomology.Geometry.Torus

@[expose] public section

/-! §4.1. The group of parametrized motions of ordered marks in a disk,
modulo the r-th powers of all twists. With the outer boundary as one
further mark this is the fundamental group of the stack of twisted
stable spheres with `m+1` marks: a pure braid and the turns of the `m`
inner frames, where every full twist about a disk and every full turn
of a frame has order dividing r. -/
noncomputable section
namespace LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

/-- Ordered motions in the disk before the power relations. -/
abbrev Motion (m : ℕ) := ordered m × Torus.Wind (Fin m)

/-- Full twists about round disks, up to all motions of the marks. -/
def round (m : ℕ) : Set (ordered m) :=
  {b | ∃ (g : Disk m) (l t : ℕ), l+t ≤ m ∧ b.val = g * twist m l t * g⁻¹}

def turning (m : ℕ) : Set (Motion m) :=
  {x | (∃ b ∈ round m, x = (b,1)) ∨ ∃ i, x = (1,Torus.axis i)}

abbrev Twisted (m r : ℕ) := Motion m ⧸ OrderedPowers.colored (turning m) r

variable {m r : ℕ} {G : Type*} [Group G]

def Twisted.lift (f : Motion m →* G) (h : ∀ x ∈ turning m, f x ^ r = 1) :
    Twisted m r →* G :=
  QuotientGroup.lift _ f (by
    change OrderedPowers.colored (turning m) r ≤ f.ker
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mpr ((map_pow f x r).trans (h x hx)))

@[simp] theorem Twisted.lift_mk (f : Motion m →* G) (h : ∀ x ∈ turning m, f x ^ r = 1)
    (x : Motion m) : Twisted.lift f h (QuotientGroup.mk' _ x) = f x := rfl

/-- The turns of the frames in the disk between the cuts `a` and `b`. -/
def span (m a b : ℕ) : Torus.Wind (Fin m) :=
  fun k => if a ≤ k.val ∧ k.val < b then Multiplicative.ofAdd (-1) else 1

/-- The geometric twist about the marks between the cuts `a` and `b`.
It turns the disk once with all the frames in it. -/
def geoMotion (m a b : ℕ) : Motion m := (⟨twist m a (b-a),twist_pure _ _ _⟩,span m a b)

variable (r) in
def geo (m a b : ℕ) : Twisted m r := QuotientGroup.mk' _ (geoMotion m a b)

theorem twist_round {l t : ℕ} (h : l+t ≤ m) :
    (⟨twist m l t,twist_pure _ _ _⟩ : ordered m) ∈ round m :=
  ⟨1,l,t,h,by simp⟩

theorem round_power {b : ordered m} (h : b ∈ round m) :
    (QuotientGroup.mk' _ ((b,1) : Motion m) : Twisted m r) ^ r = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (OrderedPowers.relation _ r (Or.inl ⟨b,h,rfl⟩))

theorem wind_power (z : Torus.Wind (Fin m)) :
    (QuotientGroup.mk' _ ((1,z) : Motion m) : Twisted m r) ^ r = 1 := by
  let f : Torus.Wind (Fin m) →* Twisted m r :=
    (QuotientGroup.mk' _).comp (MonoidHom.inr (ordered m) (Torus.Wind (Fin m)))
  have central (x y : Torus.Wind (Fin m)) : Commute (f x) (f y) := (Commute.all x y).map f
  change f z ^ r = 1
  have mem : z ∈ Subgroup.closure (Set.range (Torus.axis (J := Fin m))) := by
    rw [Torus.generated]; trivial
  induction mem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    change (QuotientGroup.mk' (OrderedPowers.colored (turning m) r)
      ((1,Torus.axis i) : Motion m)) ^ r = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (OrderedPowers.relation _ r (Or.inr ⟨i,rfl⟩))
  | one => rw [map_one,one_pow]
  | mul x y _ _ hx hy => rw [map_mul,(central x y).mul_pow,hx,hy,one_mul]
  | inv x _ hx => rw [map_inv,inv_pow,hx,inv_one]

theorem split (b : ordered m) (z : Torus.Wind (Fin m)) :
    (QuotientGroup.mk' _ (b,z) : Twisted m r) =
      QuotientGroup.mk' _ (b,1) * QuotientGroup.mk' _ (1,z) := by
  rw [← map_mul,Prod.mk_mul_mk,mul_one,one_mul]

theorem wind_commute (z : Torus.Wind (Fin m)) (x : Twisted m r) :
    Commute (QuotientGroup.mk' _ ((1,z) : Motion m)) x := by
  obtain ⟨⟨b,y⟩,rfl⟩ := QuotientGroup.mk'_surjective _ x
  refine Commute.map (Prod.commute_iff.mpr ⟨Commute.one_left b,Commute.all z y⟩) _

theorem geo_power {a b : ℕ} (h : a ≤ b) (hb : b ≤ m) : geo r m a b ^ r = 1 := by
  rw [geo,geoMotion,split,((wind_commute _ _).symm).mul_pow,wind_power,mul_one]
  exact round_power (twist_round (by omega))

/-- Nested or disjoint disks have commuting twists. -/
theorem geo_commute {a b c d : ℕ} (hb : a ≤ b) (hm : b ≤ m)
    (h : (a ≤ c ∧ d ≤ b) ∨ b ≤ c) : Commute (geo r m a b) (geo r m c d) := by
  have pure : Commute (⟨twist m a (b-a),twist_pure _ _ _⟩ : ordered m)
      ⟨twist m c (d-c),twist_pure _ _ _⟩ := by
    apply Subtype.ext
    change Commute (twist m a (b-a)) (twist m c (d-c))
    by_cases e : d ≤ c
    · rw [show d-c = 0 by omega]
      exact Commute.one_right _
    rcases h with h|h
    · exact nested (by omega) (by omega) (by omega)
    · exact disjoint (by omega)
  exact Commute.map (Prod.commute_iff.mpr ⟨pure,Commute.all _ _⟩) _

theorem around_split (l t : ℕ) :
    under m l t * over m l t = twist m l (t+1) * (twist m (l+1) t)⁻¹ := by
  rw [twist,mul_inv_cancel_right]

theorem over_last (l t : ℕ) : over m l (t+1) = gen m (l+t) * over m l t := by
  induction t generalizing l with
  | zero => simp only [over,mul_one,one_mul,Nat.add_zero]
  | succ t ih =>
    rw [over,ih,over,show l+1+t = l+(t+1) by omega,mul_assoc]

theorem under_last (l t : ℕ) : under m l (t+1) = under m l t * gen m (l+t) := by
  induction t generalizing l with
  | zero => simp only [under,mul_one,one_mul,Nat.add_zero]
  | succ t ih =>
    rw [under,ih,under,show l+1+t = l+(t+1) by omega,mul_assoc]

theorem chord_over {l t : ℕ} (h : l+t+1 < m) :
    Chords.chord m l t = (over m l t)⁻¹ * gen m (l+t) ^ 2 * over m l t := by
  induction t with
  | zero => simp only [Chords.chord,over,inv_one,one_mul,mul_one,Nat.add_zero]
  | succ t ih =>
    have c : Commute (gen m (l+t+1)) (over m l t) :=
      commute_over fun j _ _ => ((relations m).far j (l+t+1) (by omega)).symm
    have b := (relations m).three (l+t) (by omega)
    have e : gen m (l+t+1) * gen m (l+t) ^ 2 * (gen m (l+t+1))⁻¹ =
        (gen m (l+t))⁻¹ * gen m (l+t+1) ^ 2 * gen m (l+t) := by
      generalize gen m (l+t) = x at b ⊢
      generalize gen m (l+t+1) = y at b ⊢
      rw [mul_inv_eq_iff_eq_mul,mul_assoc,mul_assoc,eq_inv_mul_iff_mul_eq,pow_two,pow_two]
      calc
        _ = (x*y*x)*x := by simp only [mul_assoc]
        _ = (y*x*y)*x := by rw [b]
        _ = y*(x*y*x) := by simp only [mul_assoc]
        _ = y*(y*x*y) := by rw [b]
        _ = _ := by simp only [mul_assoc]
    rw [Chords.chord,ih (by omega),over_last]
    change gen m (l+t+1) * _ * (gen m (l+t+1))⁻¹ = _
    calc
      _ = (gen m (l+t+1) * (over m l t)⁻¹) * gen m (l+t) ^ 2 *
          (over m l t * (gen m (l+t+1))⁻¹) := by simp only [mul_assoc]
      _ = (over m l t)⁻¹ * (gen m (l+t+1) * gen m (l+t) ^ 2 * (gen m (l+t+1))⁻¹) *
          over m l t := by
            rw [c.inv_right.eq,← c.inv_left.eq]; simp only [mul_assoc]
      _ = _ := by rw [e,mul_inv_rev]; simp only [mul_assoc]; rfl

theorem chord_split {l t : ℕ} (h : l+t+1 < m) :
    Chords.chord m l t =
      (under m l t * over m l t)⁻¹ * (under m l (t+1) * over m l (t+1)) := by
  rw [chord_over h,over_last,under_last,mul_inv_rev,pow_two]
  simp only [mul_assoc,inv_mul_cancel_left]

/-- The twists about consecutive marks generate the group. -/
theorem geo_generate :
    Subgroup.closure {x | ∃ a b, a < b ∧ b ≤ m ∧ x = geo r m a b} = ⊤ := by
  let M := Subgroup.closure {x | ∃ a b, a < b ∧ b ≤ m ∧ x = geo r m a b}
  have mem {a b : ℕ} (h : a < b) (hb : b ≤ m) : geo r m a b ∈ M :=
    Subgroup.subset_closure ⟨a,b,h,hb,rfl⟩
  have frames (z : Torus.Wind (Fin m)) :
      (QuotientGroup.mk' _ ((1,z) : Motion m) : Twisted m r) ∈ M := by
    let f : Torus.Wind (Fin m) →* Twisted m r :=
      (QuotientGroup.mk' _).comp (MonoidHom.inr (ordered m) (Torus.Wind (Fin m)))
    have hw : ⊤ ≤ M.comap f := by
      rw [← Torus.generated (J := Fin m),Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      have h := M.inv_mem (mem (show i.val < i.val+1 by omega) (by omega))
      have e : (geo r m i.val (i.val+1))⁻¹ = f (Torus.axis i) := by
        rw [geo,← map_inv]
        change QuotientGroup.mk' _ _ = QuotientGroup.mk' _ ((1,Torus.axis i) : Motion m)
        apply congrArg
        apply Prod.ext
        · apply Subtype.ext
          change (twist m i.val (i.val+1-i.val))⁻¹ = 1
          rw [show i.val+1-i.val = 1 by omega]
          simp [twist,under,over]
        · funext k
          change (span m i.val (i.val+1) k)⁻¹ = Torus.axis i k
          by_cases h : k = i
          · subst k
            rw [span,ite_eq_left ⟨le_rfl,by omega⟩,Torus.axis,Pi.mulSingle_eq_same]
            rfl
          · have : k.val ≠ i.val := fun e => h (Fin.ext e)
            rw [span,ite_eq_right (by omega),Torus.axis,Pi.mulSingle_eq_of_ne h,inv_one]
      rw [e] at h
      exact h
    exact hw (Subgroup.mem_top z)
  have turns {l t : ℕ} (h : l+t ≤ m) :
      (QuotientGroup.mk' _ ((⟨twist m l t,twist_pure _ _ _⟩,1) : Motion m) : Twisted m r) ∈ M := by
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · have e : ((⟨twist m l 0,twist_pure _ _ _⟩,1) : Motion m) = 1 := rfl
      rw [e,map_one]
      exact M.one_mem
    have h₁ := M.mul_mem (mem (show l < l+t by omega) h)
      (M.inv_mem (frames (span m l (l+t))))
    have e : (l+t)-l = t := by omega
    rw [geo,geoMotion,split,mul_inv_cancel_right] at h₁
    simp only [e] at h₁
    exact h₁
  have around {l t : ℕ} (h : l+t+1 ≤ m) :
      (QuotientGroup.mk' _ ((⟨under m l t * over m l t,around_pure _ _ _⟩,1) : Motion m) :
        Twisted m r) ∈ M := by
    have h₁ := M.mul_mem (turns (show l+(t+1) ≤ m by omega))
      (M.inv_mem (turns (show l+1+t ≤ m by omega)))
    rw [← map_inv,← map_mul] at h₁
    convert h₁ using 2
    apply Prod.ext
    · exact Subtype.ext (around_split l t)
    · rfl
  have pure (b : ordered m) :
      (QuotientGroup.mk' _ ((b,1) : Motion m) : Twisted m r) ∈ M := by
    let f : ordered m →* Twisted m r :=
      (QuotientGroup.mk' _).comp (MonoidHom.inl (ordered m) (Torus.Wind (Fin m)))
    have hd : ordered m ≤ (M.comap f).map (ordered m).subtype := by
      refine (Chords.ordinary_generation (m := m)).ge.trans ((Subgroup.closure_le _).mpr ?_)
      rintro _ ⟨i,t,h,rfl⟩
      refine ⟨⟨Chords.chord m i t,Chords.chord_mem _ _ _⟩,?_,rfl⟩
      have h₁ := M.mul_mem (M.inv_mem (around (show i+t+1 ≤ m by omega)))
        (around (show i+(t+1)+1 ≤ m by omega))
      rw [← map_inv,← map_mul] at h₁
      change QuotientGroup.mk' _ _ ∈ M
      convert h₁ using 2
      apply Prod.ext
      · exact Subtype.ext (chord_split h)
      · rfl
    obtain ⟨c,hc,e⟩ := hd b.property
    have : c = b := Subtype.ext e
    subst c
    exact hc
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨b,z⟩,rfl⟩ := QuotientGroup.mk'_surjective _ x
  rw [split]
  exact M.mul_mem (pure b) (frames z)

/-- A homomorphism is determined by the twists about consecutive marks. -/
theorem hom_ext {f g : Twisted m r →* G}
    (h : ∀ a b, a < b → b ≤ m → f (geo r m a b) = g (geo r m a b)) : f = g := by
  apply MonoidHom.eq_of_eqOn_dense geo_generate
  rintro _ ⟨a,b,hab,hb,rfl⟩
  exact h a b hab hb

end LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
end
