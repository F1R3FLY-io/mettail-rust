# Default rewrite selection for named graphs


Matcher restoration builds one immutable mask when the image contains graph sorts.
An image without graph sorts retains the existing path without a mask.
A temporary source-to-program vector joins each source index to its actual dense image program identifier.
The retained mask has one bit per image program.
Both vectors use fallible reservation and remain bounded by the admitted image's program count.

Default rewrite selection excludes named members.
It retains the existing executable-disposition, rewrite-origin, endpoint-sort, and program-bound checks.
Explicit action selection and explicit program selection retain their existing behavior.
Projected execution retains its base-program boundary, so appended projection programs cannot enter default rewriting.

Restoration checks the mask's required index and endpoint conditions before it returns a matcher.
Restoration alone does not replace complete source/image admission.
The matcher and its mask belong to the same immutable admitted image as the restored automata.


The [storage contract](graph-storage.md) defines graph membership and the shared formal evidence.
Task #13967 owns this component.
Its properties vary source/program coordinates and retain the projected program bound.
Execution properties compare actual default rosters with the independent source membership roster.
Explicit action execution remains available for a selected named member.
