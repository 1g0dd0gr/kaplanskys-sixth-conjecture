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

public import LeanK6.Rigidity.Cohomology.Extension.Augment
public import LeanK6.Rigidity.Cohomology.Extension.Box

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. On every open in an SNC chart, the direct-image sections are naturally
identified with degree-zero cycles of the invariant flabby resolution. Passing across
the codimension-s stratum retains that kernel and kills the positive cohomology
degrees below s.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} (D:Atlas.Charts (Poly J true × F) (V≃ₗ[ℂ]V) I)
open LocalCochains
open Set

variable (x:Poly J true × F) (T:Gauge D (tangentPower J r) x)

abbrev localDegree (O:Set (Poly J false × F)) (n:ℕ):=
  Layer (ambientRotation J r) (tangentRep J r D x T)
    (powerBox J r F ⁻¹' O) (n+1)

abbrev diff (O:Set (Poly J false × F)) (n:ℕ):
    localDegree J r F D x T O n→ₗ[ℂ] localDegree J r F D x T O (n+1):=
  boundary _ _ _ _

def initial (O:Set (Poly J false × F)) (op:IsOpen O) :
    FlatSection D (TangentBase J O) ≃ LinearMap.ker (diff J r F D x T O 0):=
  (tangentParallelOn J r D x T O op).trans (Equiv.ofBijective _
    (opening_bijective _ _ (op.preimage (ambient_continuous J r)) (ambient_stable J r O)))

theorem initial_natural {O O':Set (Poly J false × F)} (op:IsOpen O) (op':IsOpen O')
    (h:O'⊆O) (f:FlatSection D (TangentBase J O)):
    cut (ambientRotation J r) (tangentRep J r D x T)
      (Set.preimage_mono (f:=powerBox J r F) h) 1 (initial J r F D x T O op f).val=
      (initial J r F D x T O' op' (tangentRestrictFlat J D h f)).val:=by
  have g:=opening_cut (ambientRotation J r) (tangentRep J r D x T)
    (op.preimage (ambient_continuous J r)) (op'.preimage (ambient_continuous J r))
    (ambient_stable J r O) (ambient_stable J r O') (Set.preimage_mono h)
    (tangentParallelOn J r D x T O op f)
  change _ = (opening _ _ _ _ (ambientRestrict J r (tangentRep J r D x T) h
    (tangentParallelOn J r D x T O op f))).val at g
  rw [tangentParallelOn_natural J r D x T op op' h f] at g
  exact g

theorem tangent_avoid (z:Poly J true × F) :tangentForget J z∉center J F:=by
  intro h
  obtain ⟨i⟩:=‹Nonempty J›
  exact forget_mem J z.1 i (congrFun h i)

theorem tangent_open_eq (O:Set (Poly J false × F)):
    TangentBase J (O \ center J F) = TangentBase J O:=
  Set.ext fun z=>⟨fun h=>h.1,fun h=>⟨h,tangent_avoid J F z⟩⟩

theorem forget_bijective (O:Set (Poly J false × F)):
    Function.Bijective (tangentRestrictFlat J D (Set.diff_subset (s:=O) (t:=center J F))):=by
  constructor
  · intro f g h
    apply Subtype.ext
    funext z
    exact congrFun (congrArg Subtype.val h) ⟨z.val, z.property,tangent_avoid J F z.val⟩
  intro f
  obtain ⟨s,k,m⟩:=f.property
  have q:LocalSystems.Edge.Flat D (TangentBase J O) s:=by rwa [tangent_open_eq] at k
  refine ⟨⟨fun z=>s z.val,s,q,fun _=>rfl⟩,Subtype.ext ?_⟩
  exact funext fun z=>(m z).symm

theorem retains (O:Set (Poly J false × F)) (op:IsOpen O)
    (a:localDegree J r F D x T (O \ center J F) 0)
    (z:diff J r F D x T _ 0 a=0):
    ∃!b:LinearMap.ker (diff J r F D x T O 0),
      cut (ambientRotation J r) (tangentRep J r D x T) (Set.preimage_mono (f:=powerBox J r F)
        (Set.diff_subset (s:=O) (t:=center J F))) 1 b.val=a:=by
  let O':=O \ center J F
  have u:IsOpen O':=op.sdiff (core_closed J F)
  let q:=initial J r F D x T O op
  let q':=initial J r F D x T O' u
  obtain ⟨g,hg⟩:=q'.surjective ⟨a,z⟩
  obtain ⟨b,hb⟩:=(forget_bijective J F D O).surjective g
  refine ⟨q b,?_,?_⟩
  · exact (initial_natural J r F D x T op u Set.diff_subset b).trans
      (congrArg Subtype.val ((congrArg q' hb).trans hg))
  · intro y hy
    obtain ⟨d,rfl⟩:=q.surjective y
    apply congrArg q
    apply (forget_bijective J F D O).injective
    apply q'.injective
    apply Subtype.ext
    exact (initial_natural J r F D x T op u Set.diff_subset d).symm.trans
      (hy.trans (congrArg Subtype.val ((congrArg q' hb).trans hg)).symm)

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
