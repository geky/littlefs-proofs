# littlefs-proofs

To build:

``` bash
lake build
```

To watch build:

``` bash
while true ; do inotifywait -rqe modify . ; lake build ; done
```
