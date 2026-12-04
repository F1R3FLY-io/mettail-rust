# Batch metadata archive

These files preserve existing metadata without changing executable source.
Each copy has its source path and hash in metadata-archive-manifest.json.

run-batch-r1-r5.py is the retained runner for R1 through R5.
Its hash matches all five input manifests.
run-batch.py is the current runner for R6 through R8.
Its hash matches all three input manifests.
No historical runner was reconstructed.

Each checks file matches the corresponding input manifest.
Each sources file contains the same source paths as that input manifest.
The input manifests retain the exact historical source hashes.
This archive does not claim that each historical source body remains available.

The correction patches, plans, and initial test records are exact copies of their existing originals.
Their old status text records the preparation state. It does not establish a current passing result.

The two test-results.json templates remain pending because they predate later failures and repairs.
This archive does not copy those stale templates or claim that R8 has passed.
R8 commands and source paths are included. R8 receipts remain in the existing batch directory.
