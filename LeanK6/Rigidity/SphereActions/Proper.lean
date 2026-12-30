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

public import LeanK6.Rigidity.SphereActions.Settle
public import LeanK6.Rigidity.SphereActions.Acting
public import LeanK6.ColoredSpheres.RibbonOperators.Finite
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Compactness.LocallyCompact

@[expose] public section

set_option autoImplicit false

/-! §4.1. The group of twisted motions acts properly and cocompactly on the
space of labelled stable spheres. The braids which act trivially on the
open spheres have finite index and act by deck transformations, the space
of stable spheres is compact, and only the turns of the frames act
trivially on the labels. -/
noncomputable section
namespace LeanK6.PeriodMaps.Spheres
open Topology Filter
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Labelled (barHom classes)

variable {m r : ℕ} [NeZero r]

section Index

theorem turn_period : (turn r) ^ (2*r : ℤ) = 1 := by
  apply Units.ext
  rw [zpow_mul,zpow_natCast,Units.val_pow_eq_pow_val,turn_zpow,ite_eq_left even_two,Units.val_one]

/-- Braids with the same permutation and the same crossings modulo 2r act
in the same way. -/
theorem same_action {b c : Disk m} (h₁ : (windings m b).right = (windings m c).right)
    (h₂ : ∀ i j, (2*r : ℤ) ∣ total (windings m b).left.toAdd i j-
      total (windings m c).left.toAdd i j) (u : Roots m r) : b • u = c • u := by
  refine Roots.ext fun i j => ?_
  rw [Roots.smul_w,Roots.smul_w,h₁]
  obtain ⟨k,hk⟩ := h₂ i j
  rw [show total (windings m b).left.toAdd i j = 2*r*k+total (windings m c).left.toAdd i j by omega,
    zpow_add,zpow_mul,turn_period,one_zpow,one_mul]

variable (m r) in
theorem still_index : (still m r).FiniteIndex := by
  let F := Equiv.Perm (Fin m) × (Fin m → Fin m → ZMod (2*r))
  have : NeZero (2*r) := ⟨mul_ne_zero two_ne_zero (NeZero.ne r)⟩
  let f : Disk m → F := fun b => ((windings m b).right,
    fun i j => (total (windings m b).left.toAdd i j : ZMod (2*r)))
  let φ := MulAction.toPermHom (Disk m) (Roots m r)
  have key {b c : Disk m} (h : f b = f c) : φ b = φ c := by
    refine Equiv.ext (same_action (congrArg Prod.fst h) fun i j => ?_)
    have e : (total (windings m b).left.toAdd i j : ZMod (2*r)) =
        (total (windings m c).left.toAdd i j : ZMod (2*r)) :=
      congrFun (congrFun (congrArg Prod.snd h) i) j
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e.symm
    push_cast at this
    exact this
  have fin : (Set.range φ).Finite := by
    refine ((Set.finite_univ (α := F)).image fun x => φ (Function.invFun f x)).subset ?_
    rintro _ ⟨b,rfl⟩
    exact ⟨f b,trivial,key (Function.invFun_eq ⟨b,rfl⟩)⟩
  have : Finite φ.range := fin
  exact Subgroup.finiteIndex_ker φ

variable (m r) in
theorem quiet_index : (quiet m r).FiniteIndex := by
  have := still_index m r
  exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective _)

end Index

section Bar

theorem barHom_mk (b : Disk m) (p : Labelled m r) :
    barHom m r (QuotientGroup.mk' (relators m r) b) p = b • p := rfl

theorem barHom_continuous (b : Bar m r) : Continuous (barHom m r b) := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective _ b
  exact continuous_const_smul b

theorem quiet_proj {b : Bar m r} (hb : b ∈ quiet m r) (p : Labelled m r) :
    (barHom m r b p).proj = p.proj := by
  obtain ⟨d,hd,rfl⟩ := hb
  exact still_stable hd p.proj

theorem quiet_patch {b : Bar m r} (hb : b ∈ quiet m r) (p : Labelled m r) :
    ∀ᶠ u in stalk p.proj, (barHom m r b p).patch.f u = b * p.patch.f u := by
  obtain ⟨d,hd,rfl⟩ := hb
  have h := Labelled.smul_patch d p
  rw [still_stable hd] at h
  filter_upwards [h] with u hu
  refine hu.trans ?_
  rw [mem_still.mp (inv_mem hd)]

/-- At most one deck transformation carries a small neighborhood to another one. -/
theorem quiet_apart (p q : Labelled m r) : ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q,
    {b | b ∈ quiet m r ∧ ∃ x ∈ U, barHom m r b x ∈ V}.Subsingleton := by
  by_cases h : p.proj = q.proj
  · obtain ⟨t,ht⟩ := p.patch.ratio q.patch p.mem_patch (h ▸ q.mem_patch)
    have near := Labelled.continuous_proj.continuousAt.eventually (stalk_near ht)
    refine ⟨_,(p.patch_near.and near),_,q.patch_near,?_⟩
    have key {b : Bar m r} (hb : b ∈ quiet m r) {x : Labelled m r}
        (h₁ : ∀ᶠ u in stalk x.proj, x.patch.f u = p.patch.f u)
        (h₂ : ∀ᶠ u in stalk x.proj, p.patch.f u = t * q.patch.f u)
        (h₃ : ∀ᶠ u in stalk (barHom m r b x).proj, (barHom m r b x).patch.f u = q.patch.f u) :
        b * t = 1 := by
      rw [quiet_proj hb] at h₃
      obtain ⟨u,a,b',c,d⟩ := (h₁.and (h₂.and (h₃.and (quiet_patch hb x)))).exists
      rw [c,a,b',← mul_assoc] at d
      exact right_eq_mul.mp d
    rintro b ⟨hb,x,⟨h₁,h₂⟩,h₃⟩ b' ⟨hb',x',⟨h₁',h₂'⟩,h₃'⟩
    exact mul_right_cancel ((key hb h₁ h₂ h₃).trans (key hb' h₁' h₂' h₃').symm)
  · obtain ⟨U,V,oU,oV,hU,hV,d⟩ := t2_separation h
    refine ⟨_,(oU.preimage Labelled.continuous_proj).mem_nhds hU,_,
      (oV.preimage Labelled.continuous_proj).mem_nhds hV,?_⟩
    rintro b ⟨hb,x,h₁,h₂⟩
    rw [Set.mem_preimage,quiet_proj hb] at h₂
    exact (Set.disjoint_left.mp d h₁ h₂).elim

/-- Finitely many braids carry a small neighborhood to another one. -/
theorem bar_apart (p q : Labelled m r) : ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q,
    {b | ∃ x ∈ U, barHom m r b x ∈ V}.Finite := by
  have := quiet_index m r
  let R : Bar m r ⧸ quiet m r → Bar m r := Quotient.out
  choose U hU V hV sub using fun ρ : Bar m r ⧸ quiet m r => quiet_apart (barHom m r (R ρ) p) q
  refine ⟨⋂ ρ, barHom m r (R ρ) ⁻¹' U ρ,iInter_mem.mpr fun ρ =>
    (barHom_continuous _).continuousAt.preimage_mem_nhds (hU ρ),⋂ ρ, V ρ,iInter_mem.mpr hV,?_⟩
  refine (Set.finite_iUnion fun ρ => (sub ρ).finite.image fun c => c * R ρ).subset ?_
  rintro b ⟨x,hx,hb⟩
  let ρ : Bar m r ⧸ quiet m r := QuotientGroup.mk b
  have mem : (R ρ)⁻¹ * b ∈ quiet m r := QuotientGroup.eq.mp (QuotientGroup.out_eq' ρ)
  have mem' : b * (R ρ)⁻¹ ∈ quiet m r := (Subgroup.Normal.mem_comm_iff inferInstance).mp mem
  refine Set.mem_iUnion.mpr ⟨ρ,b * (R ρ)⁻¹,⟨mem',barHom m r (R ρ) x,Set.mem_iInter.mp hx ρ,?_⟩,
    inv_mul_cancel_right _ _⟩
  rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right]
  exact Set.mem_iInter.mp hb ρ

theorem bar_proper {K : Set (Labelled m r)} (hK : IsCompact K) :
    {b | ∃ p ∈ K, barHom m r b p ∈ K}.Finite := by
  have h : {b : Bar m r | ∃ x : Labelled m r × Labelled m r, x ∈ K ×ˢ K ∧
      barHom m r b x.1 = x.2}.Finite := by
    refine (hK.prod hK).induction_on (p := fun S => {b : Bar m r | ∃ x, x ∈ S ∧
      barHom m r b x.1 = x.2}.Finite) ?_ ?_ ?_ ?_
    · refine Set.finite_empty.subset ?_
      rintro b ⟨x,hx,-⟩; exact hx.elim
    · rintro S T h fin
      refine fin.subset ?_
      rintro b ⟨x,hx,e⟩; exact ⟨x,h hx,e⟩
    · rintro S T h₁ h₂
      refine (h₁.union h₂).subset ?_
      rintro b ⟨x,hx | hx,e⟩
      · exact Or.inl ⟨x,hx,e⟩
      · exact Or.inr ⟨x,hx,e⟩
    · rintro ⟨p,q⟩ -
      obtain ⟨U,hU,V,hV,fin⟩ := bar_apart p q
      refine ⟨U ×ˢ V,nhdsWithin_le_nhds (prod_mem_nhds hU hV),fin.subset ?_⟩
      rintro b ⟨x,hx,e⟩
      exact ⟨x.1,hx.1,by rw [e]; exact hx.2⟩
  refine h.subset ?_
  rintro b ⟨p,hp,hb⟩
  exact ⟨(p,barHom m r b p),⟨hp,hb⟩,rfl⟩

end Bar

section Frames

/-- The turns of the frames have finitely many classes. -/
theorem frames_finite : (Set.range fun z : Torus.Wind (Fin m) =>
    (QuotientGroup.mk' _ ((1,z) : Motion m) : Twisted m r)).Finite := by
  have r0 : (0 : ℤ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  let S : Set (Torus.Wind (Fin m)) := Set.pi Set.univ fun _ =>
    Multiplicative.ofAdd '' Set.Ico (0 : ℤ) r
  have fin : S.Finite := Set.Finite.pi fun _ => (Set.finite_Ico _ _).image _
  refine (fin.image fun z => (QuotientGroup.mk' _ ((1,z) : Motion m) : Twisted m r)).subset ?_
  rintro _ ⟨z,rfl⟩
  let w : Torus.Wind (Fin m) := fun i => Multiplicative.ofAdd ((z i).toAdd / r)
  let z' : Torus.Wind (Fin m) := fun i => Multiplicative.ofAdd ((z i).toAdd % r)
  refine ⟨z',fun i _ => ⟨_,⟨Int.emod_nonneg _ r0.ne',Int.emod_lt_of_pos _ r0⟩,rfl⟩,?_⟩
  have e : z = z' * w ^ r := by
    funext i
    apply Multiplicative.toAdd.injective
    change (z i).toAdd = (z i).toAdd % r+((w i) ^ r).toAdd
    rw [toAdd_pow,nsmul_eq_mul]
    exact (Int.emod_add_mul_ediv _ _).symm
  have k : ((1,z) : Motion m) = (1,z') * (1,w) ^ r := Prod.ext (by
    change (1 : ordered m) = 1 * 1 ^ r
    rw [one_pow,one_mul]) e
  change QuotientGroup.mk' _ ((1,z') : Motion m) = QuotientGroup.mk' _ ((1,z) : Motion m)
  rw [k,map_mul,map_pow,wind_power,mul_one]

omit [NeZero r] in
/-- The braids whose motions are trivial modulo the powers of the twists. -/
theorem relators_motion {b : Disk m} (hb : b ∈ relators m r) : ∃ h : b ∈ ordered m,
    (QuotientGroup.mk' _ ((⟨b,h⟩,1) : Motion m) : Twisted m r) = 1 := by
  let A : Subgroup (Disk m) := {
    carrier := {b | ∃ h : b ∈ ordered m,
      (QuotientGroup.mk' _ ((⟨b,h⟩,1) : Motion m) : Twisted m r) = 1}
    one_mem' := ⟨one_mem _,map_one _⟩
    mul_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      refine ⟨mul_mem ha hb,?_⟩
      have e : ((⟨a*b,mul_mem ha hb⟩,1) : Motion m) = (⟨a,ha⟩,1) * (⟨b,hb⟩,1) := rfl
      rw [e,map_mul,ea,eb,one_mul]
    inv_mem' := by
      rintro a ⟨ha,ea⟩
      refine ⟨inv_mem ha,?_⟩
      have e : ((⟨a⁻¹,inv_mem ha⟩,1) : Motion m) = (⟨a,ha⟩,1)⁻¹ := rfl
      rw [e,map_inv,ea,inv_one] }
  have normal : A.Normal := ⟨fun a ha c => by
    obtain ⟨ha,ea⟩ := ha
    refine ⟨orderedNormal.conj_mem a ha c,?_⟩
    have := congrArg (conjDisk r c) ea
    rw [conjDisk_mk,map_one] at this
    exact this⟩
  have le : relators m r ≤ A := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨l,t,h,rfl⟩
    refine ⟨(ordered m).pow_mem (twist_pure m l t) r,?_⟩
    have := round_power (r := r) (twist_round h)
    rw [← map_pow] at this
    exact this
  exact le hb

omit [NeZero r] in
theorem classes_mk (x : Motion m) : classes m r (QuotientGroup.mk' _ x) =
    QuotientGroup.mk' (relators m r) x.1.val := rfl

theorem classes_finite (b : Bar m r) : (classes m r ⁻¹' {b}).Finite := by
  rcases Set.eq_empty_or_nonempty (classes m r ⁻¹' {b}) with h | ⟨g₀,h₀⟩
  · rw [h]; exact Set.finite_empty
  refine (frames_finite.image fun g => g₀ * g).subset fun g hg => ?_
  have k : classes m r (g₀⁻¹ * g) = 1 := by
    rw [map_mul,map_inv,show classes m r g₀ = b from h₀,show classes m r g = b from hg,
      inv_mul_cancel]
  obtain ⟨⟨c,z⟩,e⟩ := QuotientGroup.mk'_surjective _ (g₀⁻¹ * g)
  rw [← e,classes_mk] at k
  obtain ⟨_,one⟩ := relators_motion ((QuotientGroup.eq_one_iff _).mp k)
  refine ⟨_,⟨z,rfl⟩,?_⟩
  change g₀ * QuotientGroup.mk' _ ((1,z) : Motion m) = g
  have s := split (r := r) c z
  rw [show (QuotientGroup.mk' _ ((c,1) : Motion m) : Twisted m r) = 1 from one,one_mul] at s
  rw [← s,e,mul_inv_cancel_left]

end Frames

section Twisted

theorem twisted_smul (g : Twisted m r) (p : Labelled m r) :
    g • p = barHom m r (classes m r g) p := rfl

instance : ContinuousConstSMul (Twisted m r) (Labelled m r) :=
  ⟨fun g => barHom_continuous (classes m r g)⟩

/-- The action of the group of twisted motions is proper. -/
theorem twisted_proper {K : Set (Labelled m r)} (hK : IsCompact K) :
    {g : Twisted m r | ∃ p ∈ K, g • p ∈ K}.Finite :=
  (bar_proper hK).preimage' fun b _ => classes_finite b

/-- A compact set meets the orbits of the deck transformations. -/
theorem exists_compact_deck : ∃ K : Set (Labelled m r), IsCompact K ∧
    ∀ p, ∃ d : Disk m, d • p ∈ K := by
  have loc (y : Stable m r) : ∃ (q : Patch m r) (N : Set (Stable m r)), N ∈ 𝓝 y ∧ IsCompact N ∧
      N ⊆ q.V := by
    obtain ⟨q,hq,-⟩ := exists_patch y univ_mem
    obtain ⟨N,hN,sub,cN⟩ := local_compact_nhds (q.opens.mem_nhds hq)
    exact ⟨q,N,hN,cN,sub⟩
  choose q N hN cN sub using loc
  obtain ⟨t,-,ht⟩ := isCompact_univ.elim_nhds_subcover N fun y _ => hN y
  have cont (y : Stable m r) : ContinuousOn (fun y' => Labelled.point y' (q y)) (N y) :=
    fun y' hy' => (Labelled.continuousAt_of continuousAt_id (q y) (sub y hy') (by
      filter_upwards [(q y).opens.mem_nhds (sub y hy')] with z hz
      exact Labelled.patch_point hz)).continuousWithinAt
  refine ⟨⋃ y ∈ t, (fun y' => Labelled.point y' (q y)) '' N y,
    t.isCompact_biUnion fun y _ => (cN y).image_of_continuousOn (cont y),fun p => ?_⟩
  obtain ⟨y,hy,hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p.proj))
  obtain ⟨⟨_,d,hd,rfl⟩,hc⟩ := p.patch.ratio (q y) p.mem_patch (sub y hp)
  refine ⟨d⁻¹,Set.mem_iUnion₂.mpr ⟨y,hy,p.proj,hp,?_⟩⟩
  have qd : QuotientGroup.mk' (relators m r) d⁻¹ ∈ quiet m r := ⟨d⁻¹,inv_mem hd,rfl⟩
  have e : (barHom m r (QuotientGroup.mk' (relators m r) d⁻¹) p).proj = p.proj := quiet_proj qd p
  refine (Labelled.ext (p := barHom m r (QuotientGroup.mk' (relators m r) d⁻¹) p)
    (q := Labelled.point p.proj (q y)) e (Eventually.frequently ?_)).symm
  rw [e]
  filter_upwards [quiet_patch qd p,hc,Labelled.patch_point (sub y hp)] with u h₁ h₂ h₃
  rw [h₁,h₂,h₃,map_inv,inv_mul_cancel_left]

variable (m r) in
/-- The action of the group of twisted motions is cocompact. -/
theorem twisted_cocompact : ∃ K : Set (Labelled m r), IsCompact K ∧
    ∀ p, ∃ g : Twisted m r, g • p ∈ K := by
  obtain ⟨K,hK,h⟩ := exists_compact_deck (m := m) (r := r)
  have := quotient_finite m
  let R : Disk m ⧸ ordered m → Disk m := Quotient.out
  refine ⟨⋃ ρ, (fun p => (R ρ)⁻¹ • p) '' K,isCompact_iUnion fun ρ =>
    hK.image (continuous_const_smul _),fun p => ?_⟩
  obtain ⟨d,hd⟩ := h p
  let ρ : Disk m ⧸ ordered m := QuotientGroup.mk d
  have mem : (R ρ)⁻¹ * d ∈ ordered m := QuotientGroup.eq.mp (QuotientGroup.out_eq' ρ)
  refine ⟨QuotientGroup.mk' _ ((⟨_,mem⟩,1) : Motion m),Set.mem_iUnion.mpr ⟨ρ,d • p,hd,?_⟩⟩
  rw [Labelled.motion_smul]
  exact (mul_smul _ _ _).symm
end Twisted

end LeanK6.PeriodMaps.Spheres
end
