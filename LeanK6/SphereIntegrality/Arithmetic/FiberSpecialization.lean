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

public import LeanK6.SphereIntegrality.Arithmetic.RelRigidity
public import Mathlib.Topology.Separation.Profinite
public import LeanK6.SphereIntegrality.Arithmetic.Spread

@[expose] public section

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Reducing the residue-kernel property to prime-to-r specialization
after each finite tame base change. A finite quotient of the kernel
extends to a finite quotient of some open subgroup above the kernel. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
universe u
namespace ResidueKernel
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (N : Subgroup G) {T : Type u} [Group T]

def OnCovers (r : ℕ) : Prop :=
  ∀ (H : OpenSubgroup G), N ≤ H.toSubgroup →
    ∀ (T : Type u) [Group T] [Finite T] (f : H →* T),
      IsOpen (f.ker : Set H) → ¬ r ∣ Nat.card T → ∀ g : H, g.val ∈ N → f g = 1

theorem small_normal (f : N →* T) (hf : IsOpen (f.ker : Set N)) :
    ∃ U : OpenNormalSubgroup G, ∀ n : N, n.val ∈ U → f n = 1 := by
  obtain ⟨A,hA,eq⟩ := isOpen_induced_iff.mp hf
  have one : (1 : G) ∈ A := by
    change (1 : N) ∈ Subtype.val ⁻¹' A
    rw [eq]
    exact f.ker.one_mem
  obtain ⟨B,hB,b,e⟩ := compact_exists_isClopen_in_isOpen hA one
  obtain ⟨H,l⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hB b
  letI : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U : OpenNormalSubgroup G := {
    toSubgroup := H.toSubgroup.normalCore
    isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (H.toSubgroup.normalCore_isClosed H.isClosed) }
  refine ⟨U,fun n hn => ?_⟩
  apply MonoidHom.mem_ker.mp
  change n ∈ (f.ker : Set N)
  rw [← eq]
  exact e (l (H.toSubgroup.normalCore_le hn))

theorem extend_open (f : N →* T) (hf : IsOpen (f.ker : Set N)) :
    ∃ (H : OpenSubgroup G) (j : N ≤ H.toSubgroup) (F : H →* T),
      IsOpen (F.ker : Set H) ∧ ∀ n : N, F ⟨n.val,j n.property⟩ = f n := by
  obtain ⟨U,hU⟩ := small_normal N f hf
  let q := QuotientGroup.mk' U.toSubgroup
  let L := q.comp N.subtype
  have e (x y : N) (h : L x = L y) : f x = f y := by
    apply mul_inv_eq_one.mp
    rw [← map_inv,← map_mul]
    apply hU
    apply (QuotientGroup.eq_one_iff _).mp
    change L (x*y⁻¹) = 1
    rw [map_mul,map_inv,h,mul_inv_cancel]
  let W := L.range.comap q
  have b : U.toSubgroup ≤ W := by
    intro x hx
    change q x ∈ L.range
    have ex : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    rw [ex]
    exact L.range.one_mem
  let H : OpenSubgroup G := {
    toSubgroup := W
    isOpen' := W.isOpen_of_mem_nhds (Filter.mem_of_superset U.toOpenSubgroup.mem_nhds_one b) }
  have j : N ≤ H.toSubgroup := fun x hx => ⟨⟨x,hx⟩,rfl⟩
  have lift (x : H) : ∃ n : N, L n = q x.val := x.property
  choose s hs using lift
  let F : H →* T := {
    toFun x := f (s x)
    map_one' := by
      have z : L (s 1) = L 1 := by rw [hs,Subgroup.coe_one,map_one,map_one]
      exact (e _ _ z).trans (map_one f)
    map_mul' x y := by
      rw [← map_mul]
      apply e
      rw [hs,Subgroup.coe_mul,map_mul,map_mul,hs,hs] }
  refine ⟨H,j,F,?_,fun n => e _ _ (hs ⟨n.val,j n.property⟩)⟩
  letI : ContinuousMul H := inferInstanceAs (ContinuousMul H.toSubgroup)
  apply F.ker.isOpen_of_mem_nhds (g := 1)
  have op : IsOpen ((Subtype.val : H → G) ⁻¹' (U : Set G)) :=
    U.isOpen.preimage continuous_subtype_val
  apply Filter.mem_of_superset (op.mem_nhds (show (1 : H).val ∈ U from U.one_mem))
  intro x hx
  change f (s x) = 1
  have h : q x.val = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  exact (e _ (1 : N) (by rw [hs,h,map_one])).trans (map_one f)

theorem of_covers [CompactSpace N] (r : ℕ) (h : OnCovers N r) : ResidueKernel r N := by
  intro U d
  let f := QuotientGroup.mk' U.toSubgroup
  have hf : IsOpen (f.ker : Set N) := by
    unfold f
    rw [QuotientGroup.ker_mk']
    exact U.isOpen
  obtain ⟨H,j,F,hF,e⟩ := extend_open N f hf
  apply top_unique
  intro n _
  apply (QuotientGroup.eq_one_iff n).mp
  change f n = 1
  rw [← e]
  exact h H j _ F hF d _ n.property

theorem primeTo {Δ : Type*} [Group Δ] (r : ℕ) (sp : G →* Δ)
    (h : OnCovers sp.ker r) : PrimeTo r sp := by
  intro U d g hg
  let H := (⊤ : OpenSubgroup G)
  let f := (QuotientGroup.mk' U.toSubgroup).comp H.toSubgroup.subtype
  have hf : IsOpen (f.ker : Set H) := by
    have e : (f.ker : Set H) = (Subtype.val : H → G) ⁻¹' (U : Set G) := by
      ext x
      exact QuotientGroup.eq_one_iff x.val
    rw [e]
    exact U.isOpen.preimage continuous_subtype_val
  apply (QuotientGroup.eq_one_iff g).mp
  exact h H le_top _ f hf d ⟨g,Subgroup.mem_top g⟩ hg

end ResidueKernel
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end

section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
Identifying the geometric subgroup of the arithmetic group. Here H⁰(Hom) is determined
by the dense discrete representation and the prime-to-residue restriction on all tame
covers implies the kernel condition used for infinitesimal classes.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
namespace GoodFiber
open Module Prof
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {s : Set Γ} {m r : ℕ} (D : GoodFiber s m)
  {l : ℕ} [Fact l.Prime] (σ : ℂ ≃+* PadicAlgCl l)
  (ρ θ : D.Δ →* End ℂ V)

theorem hzero (a : Lisse σ ρ) (b : Lisse σ θ) :
    HZero (ρ.comp D.G.subtype) (θ.comp D.G.subtype) =
    HZero (ρ.comp D.δ) (θ.comp D.δ) := by
  apply Submodule.ext
  intro u
  constructor
  · exact fun h g => h ⟨D.δ g,D.into g⟩
  intro h g x
  apply sub_eq_zero.mp
  apply (forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  rw [map_sub,sub_eq_zero]
  apply σ.injective
  have c := isClosed_eq (a x (f.comp u)) (b (u x) f)
  refine closure_minimal ?_ c (D.dense g.property)
  rintro _ ⟨t,rfl⟩
  exact congrArg (fun v => σ (f v)) (h t x)

structure Specialization (r : ℕ) where
  sp : Completion Γ →* D.G
  cont : Continuous sp
  onto : Function.Surjective sp
  point : ∀ x : Γ, (sp (iota Γ x)).val = D.δ x
  tame : ResidueKernel r sp.ker

theorem specialization {A : MulAut (Completion Γ)}
    (S : Sequence (Completion Γ) D.Δ A) (e : S.geo.comp (iota Γ) = D.δ)
    (k : D.G = S.deg.ker) (t : ResidueKernel.OnCovers S.geo.ker r) [T2Space D.Δ] :
    Nonempty (D.Specialization r) := by
  have eg : S.geo.range = D.G := S.exact_range.trans k.symm
  let sp := S.geo.codRestrict D.G (fun g => eg ▸ (show S.geo g ∈ S.geo.range from ⟨g,rfl⟩))
  have eq : sp.ker = S.geo.ker := by
    apply Subgroup.ext
    intro g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
    rfl
  refine ⟨⟨sp,S.cg.subtype_mk _,?_,fun x => DFunLike.congr_fun e x,?_⟩⟩
  · intro d
    obtain ⟨g,hg⟩ := show d.val ∈ S.geo.range from eg.symm ▸ d.property
    exact ⟨g,Subtype.ext hg⟩
  rw [eq]
  have c : IsClosed (S.geo.ker : Set (Completion Γ)) := isClosed_eq S.cg continuous_const
  letI : CompactSpace S.geo.ker := isCompact_iff_compactSpace.mp c.isCompact
  exact ResidueKernel.of_covers _ _ t

end GoodFiber
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic
end
end
